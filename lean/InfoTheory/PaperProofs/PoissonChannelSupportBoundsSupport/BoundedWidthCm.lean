/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.BoundedWidthFull
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.HalfLineExistence

/-!
# Theorem 5 (Part 1 Complete): Complex Analytic `C^m` Poisson–Gaussian Convergence & Exact Support Transfer

Closes Handover Item **8** (Part 1 of `thm:bounded-width`, Appendix D Step 1 of
`paper/poisson-channel-support-bounds/main.tex`) completely unconditionally:
1. `awgnM`, `awgnDiv`, `awgnDivC`, `awgnCap`, `awgnKKTGap`: AWGN KKT gap on `[-a₀, a₀]` and its
   entire complex extension, plus **first-principles uniqueness** (`awgn_kkt_uniqueness`) via
   `bilateral_laplace_uniqueness`.
2. `centeredPrior`, `poissonM`, `poissonCenteredKKTC`: complex analytic extension of
   `poissonCenteredKKT opt` to `closedBall (0 : ℂ) R` (`r = b + a / 2 ≥ 4 (R + 2)`).
3. `complex_log_one_add_sub_quad_le` and `complex_poisson_local_limit`: complex standardized
   Poisson local limit on `closedBall (0 : ℂ) R × [-T, T]` deduced directly from real
   `stirling_poisson_local_limit` at `x = 0`.
4. `poissonCenteredKKTC_tendsto_uniform`: uniform convergence of `poissonCenteredKKTC (opt n)`
   to `awgnDivC P - awgnCap P` on `closedBall (0 : ℂ) R` whenever `centeredPrior (opt n) ⇒ P`.
5. `poissonCenteredKKT_Cm_tendsto`: uniform `C^m` convergence for **every** `m : ℕ` via Cauchy's
   derivative estimate (`Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le`).
6. `centeredPrior_tendsto_awgn` & `theorem5_part1_complete`: full unconditional Part 1 of
   Theorem 5 discharging both `houtside` and `hCk_int` in `theorem5_support_transfer_full`.
-/

open scoped BigOperators Topology Real Classical ENNReal NNReal BoundedContinuousFunction
open Filter Real Set MeasureTheory Complex Metric
open InfoTheory InfoTheory.Problems.PoissonChannelDiscreteCapacity
open InfoTheory.Solutions.PoissonChannelDiscreteCapacitySquarePeak

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ## 1. AWGN KKT Gap, Entire Extension, and Uniqueness -/

/-- AWGN likelihood ratio mixture `M_P(v) = ∫ s, exp(s v - s^2 / 2) dP(s)`. -/
noncomputable def awgnM (P : ProbabilityMeasure ℝ) (v : ℝ) : ℝ :=
  ∫ s : ℝ, Real.exp (s * v - s ^ 2 / 2) ∂(P : Measure ℝ)

/-- AWGN pointwise divergence `d_P(t) = t^2 / 2 - ∫ v, φ(v - t) log M_P(v) dv`. -/
noncomputable def awgnDiv (P : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  t ^ 2 / 2 - ∫ v : ℝ, gaussPdf (v - t) * Real.log (awgnM P v)

/-- Complex entire extension of `awgnDiv P`:
    `d_P(z) = z^2 / 2 - ∫ v, (2π)^{-1/2} exp(-(v - z)^2 / 2) log M_P(v) dv`. -/
noncomputable def awgnDivC (P : ProbabilityMeasure ℝ) (z : ℂ) : ℂ :=
  z ^ 2 / 2 - ∫ v : ℝ, ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
    Complex.exp (-(((v : ℂ) - z) ^ 2) / 2) * (Real.log (awgnM P v) : ℂ)

/-- AWGN mutual information `I(P) = ∫ t, d_P(t) dP(t)`. -/
noncomputable def awgnCap (P : ProbabilityMeasure ℝ) : ℝ :=
  ∫ t : ℝ, awgnDiv P t ∂(P : Measure ℝ)

/-- AWGN KKT gap `d_P(t) - I(P)`. -/
noncomputable def awgnKKTGap (P : ProbabilityMeasure ℝ) (t : ℝ) : ℝ :=
  awgnDiv P t - awgnCap P

/-- Basic properties of `awgnM P` when `P` is supported on `[-A, A]`:
    positive, continuous, and `|log (awgnM P v)| ≤ A * |v| + A^2 / 2`. -/
lemma awgnM_props {A : ℝ} (hA : 0 ≤ A) {P : ProbabilityMeasure ℝ}
    (hsupp : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) :
    (∀ v : ℝ, Real.exp (-(A * |v| + A ^ 2 / 2)) ≤ awgnM P v ∧
      awgnM P v ≤ Real.exp (A * |v|)) ∧
    (∀ v : ℝ, 0 < awgnM P v) ∧
    Continuous (awgnM P) ∧
    (∀ v : ℝ, |Real.log (awgnM P v)| ≤ A * |v| + A ^ 2 / 2) := by
  have hae : ∀ᵐ s ∂(P : Measure ℝ), s ∈ Icc (-A) A := by
    rw [ae_iff]; convert hsupp using 2
  have hbounds : ∀ v : ℝ, Real.exp (-(A * |v| + A ^ 2 / 2)) ≤ awgnM P v ∧
      awgnM P v ≤ Real.exp (A * |v|) := by
    intro v
    have hint : Integrable (fun s : ℝ => Real.exp (s * v - s ^ 2 / 2)) (P : Measure ℝ) := by
      refine (integrable_const (Real.exp (A * |v|))).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [hae] with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have h1 : s * v ≤ |s| * |v| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |s| ≤ A := abs_le.mpr hs
      nlinarith [sq_nonneg s, abs_nonneg v]
    constructor
    · have hlo : ∀ᵐ s ∂(P : Measure ℝ), Real.exp (-(A * |v| + A ^ 2 / 2)) ≤ Real.exp (s * v - s ^ 2 / 2) := by
        filter_upwards [hae] with s hs
        apply Real.exp_le_exp.mpr
        have h1 : -(A * |v|) ≤ s * v := by
          have ha : -(|s| * |v|) ≤ s * v := by rw [← abs_mul]; exact neg_abs_le _
          have hb : |s| ≤ A := abs_le.mpr hs
          nlinarith [abs_nonneg v]
        have h2 : s ^ 2 ≤ A ^ 2 := by rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) (abs_le.mpr hs) 2
        linarith
      have hmono := integral_mono_ae (integrable_const _) hint hlo
      simpa [awgnM] using hmono
    · have hhi : ∀ᵐ s ∂(P : Measure ℝ), Real.exp (s * v - s ^ 2 / 2) ≤ Real.exp (A * |v|) := by
        filter_upwards [hae] with s hs
        apply Real.exp_le_exp.mpr
        have h1 : s * v ≤ |s| * |v| := by rw [← abs_mul]; exact le_abs_self _
        have h2 : |s| ≤ A := abs_le.mpr hs
        nlinarith [sq_nonneg s, abs_nonneg v]
      have hmono := integral_mono_ae hint (integrable_const _) hhi
      simpa [awgnM] using hmono
  have hpos : ∀ v : ℝ, 0 < awgnM P v := fun v => lt_of_lt_of_le (Real.exp_pos _) (hbounds v).1
  have hcont : Continuous (awgnM P) := by
    rw [continuous_iff_continuousAt]
    intro v₀
    refine continuousAt_of_dominated (bound := fun _ : ℝ => Real.exp (A * (|v₀| + 1))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun v => (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [Metric.ball_mem_nhds v₀ zero_lt_one] with v hv
      filter_upwards [hae] with s hs
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.mpr
      have hdv : |v - v₀| < 1 := by rwa [Metric.mem_ball, Real.dist_eq] at hv
      have hv_le : |v| ≤ |v₀| + 1 := by
        have := abs_sub_abs_le_abs_sub v v₀; linarith
      have h1 : s * v ≤ |s| * |v| := by rw [← abs_mul]; exact le_abs_self _
      have h2 : |s| ≤ A := abs_le.mpr hs
      nlinarith [sq_nonneg s, abs_nonneg v]
    · exact integrable_const _
    · exact Eventually.of_forall fun s => (by fun_prop : Continuous _).continuousAt
  have hlog : ∀ v : ℝ, |Real.log (awgnM P v)| ≤ A * |v| + A ^ 2 / 2 := fun v => by
    have h1 := Real.log_le_log (Real.exp_pos _) (hbounds v).1
    have h2 := Real.log_le_log (hpos v) (hbounds v).2
    rw [Real.log_exp] at h1 h2
    rw [abs_le]; constructor <;> linarith [sq_nonneg A]
  exact ⟨hbounds, hpos, hcont, hlog⟩

/-- `awgnDivC P` is differentiable everywhere on `ℂ` and equals `(awgnDiv P t : ℂ)` on `ℝ`. -/
lemma awgnDivC_differentiable_and_real {A : ℝ} (hA : 0 ≤ A) {P : ProbabilityMeasure ℝ}
    (hsupp : (P : Measure ℝ) (Icc (-A) A)ᶜ = 0) :
    Differentiable ℂ (awgnDivC P) ∧ ∀ t : ℝ, awgnDivC P (t : ℂ) = (awgnDiv P t : ℂ) := by
  obtain ⟨_, hpos, hcont, hlog⟩ := awgnM_props hA hsupp
  constructor
  · intro z₀
    refine ((differentiableAt_id.pow 2).div_const 2).sub ?_
    -- Differentiate under the integral sign on `ball z₀ 1`!
    set R₀ : ℝ := ‖z₀‖ + 2
    have hR0_pos : 0 < R₀ := by positivity
    let f : ℂ → ℝ → ℂ := fun z v =>
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(((v : ℂ) - z) ^ 2) / 2) * (Real.log (awgnM P v) : ℂ)
    let f' : ℂ → ℝ → ℂ := fun z v =>
      ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * (((v : ℂ) - z) * Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)) *
        (Real.log (awgnM P v) : ℂ)
    let bound : ℝ → ℝ := fun v =>
      Real.exp (R₀ ^ 2) * (|v| + R₀) * (A * |v| + A ^ 2 / 2) * Real.exp (-(v ^ 2) / 4)
    have hbound_int : Integrable bound volume := by
      have hbase := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)
      have hC_pos : 0 ≤ Real.exp (R₀ ^ 2) * ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * 200 := by positivity
      refine (hbase.const_mul (Real.exp (R₀ ^ 2) * ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * 200)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (by dsimp [bound]; positivity)]
      dsimp [bound]
      have hpoly : (|v| + R₀) * (A * |v| + A ^ 2 / 2) ≤ ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * (1 + v ^ 2) := by
        have hR0 : 0 < R₀ := by dsimp [R₀]; linarith [norm_nonneg z₀]
        have h1 : |v| + R₀ ≤ (R₀ + 1) * (1 + |v|) := by nlinarith [abs_nonneg v, hR0]
        have h2 : A * |v| + A ^ 2 / 2 ≤ (A + 1) * (A ^ 2 / 2 + 1) * (1 + |v|) := by
          have ha1 : A ≤ (A + 1) * (A ^ 2 / 2 + 1) := by nlinarith [hA, sq_nonneg A]
          have ha2 : A ^ 2 / 2 ≤ (A + 1) * (A ^ 2 / 2 + 1) := by nlinarith [hA, sq_nonneg A]
          nlinarith [abs_nonneg v, ha1, ha2]
        have h3 : (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2) := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
        -- Even simpler: `|v| ≤ 1 + v^2`, `(|v| + R₀) * (A * |v| + A^2/2) = A v^2 + (A R₀ + A^2/2) |v| + R₀ A^2/2`
        have hv1 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
        have hsq : |v| ^ 2 = v ^ 2 := sq_abs v
        have hexp : (|v| + R₀) * (A * |v| + A ^ 2 / 2) = A * v ^ 2 + (A * R₀ + A ^ 2 / 2) * |v| + R₀ * (A ^ 2 / 2) := by
          nlinarith [hsq]
        have h4 : (A * R₀ + A ^ 2 / 2) * |v| ≤ (A * R₀ + A ^ 2 / 2) * (1 + v ^ 2) :=
          mul_le_mul_of_nonneg_left hv1 (by positivity)
        have hc : A * v ^ 2 + (A * R₀ + A ^ 2 / 2) * (1 + v ^ 2) + R₀ * (A ^ 2 / 2) ≤
            ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * (1 + v ^ 2) := by
          have hsub : ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * (1 + v ^ 2) -
              (A * v ^ 2 + (A * R₀ + A ^ 2 / 2) * (1 + v ^ 2) + R₀ * (A ^ 2 / 2)) =
              (A * R₀ * (A ^ 2 / 2) + A * (A ^ 2 / 2) + R₀ + 1) * (1 + v ^ 2) +
              R₀ * (A ^ 2 / 2) * v ^ 2 + A := by ring
          have hnn : 0 ≤ (A * R₀ * (A ^ 2 / 2) + A * (A ^ 2 / 2) + R₀ + 1) * (1 + v ^ 2) +
              R₀ * (A ^ 2 / 2) * v ^ 2 + A := by positivity
          linarith
        linarith
      have hexp8 : (1 + v ^ 2) * Real.exp (-(v ^ 2) / 8) ≤ 200 := by
        have h1 : v ^ 2 / 8 ≤ Real.exp (v ^ 2 / 8) := by linarith [Real.add_one_le_exp (v ^ 2 / 8)]
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(v ^ 2) / 8)).le
        rw [← Real.exp_add, show -(v ^ 2) / 8 + v ^ 2 / 8 = 0 by ring, Real.exp_zero] at h2
        have h3 : Real.exp (-(v ^ 2) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
        linarith
      have hsplit : Real.exp (-(v ^ 2) / 4) = Real.exp (-(v ^ 2) / 8) * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hprod := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (-(v ^ 2) / 8)).le
      have hstep : (|v| + R₀) * (A * |v| + A ^ 2 / 2) * Real.exp (-(v ^ 2) / 8) ≤
          ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * 200 := by
        calc _ ≤ ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * ((1 + v ^ 2) * Real.exp (-(v ^ 2) / 8)) := by linarith
          _ ≤ ((A + 1) * (R₀ + 1) * (A ^ 2 / 2 + 1)) * 200 :=
              mul_le_mul_of_nonneg_left hexp8 (by positivity)
      have hstep2 := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (R₀ ^ 2)).le
      have hstep3 := mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos (-(1 / 8 : ℝ) * v ^ 2)).le
      linarith
    have hnorm_exp : ∀ z ∈ ball z₀ 1, ∀ v : ℝ,
        ‖Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)‖ ≤ Real.exp (R₀ ^ 2) * Real.exp (-(v ^ 2) / 4) := by
      intro z hz v
      rw [Complex.norm_exp]
      have hz_norm : ‖z‖ ≤ R₀ := by
        have h1 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
        have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        dsimp [R₀]; linarith
      have hre_eq : (-(((v : ℂ) - z) ^ 2) / 2).re = -((v - z.re) ^ 2 - z.im ^ 2) / 2 := by
        simp [sq, Complex.mul_re, Complex.mul_im]
      rw [hre_eq, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hzr : z.re ^ 2 ≤ R₀ ^ 2 := by
        have := abs_le.mpr ⟨neg_le_of_abs_le ((Complex.abs_re_le_norm z).trans hz_norm),
          le_of_abs_le ((Complex.abs_re_le_norm z).trans hz_norm)⟩
        rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz_norm) 2
      have hzi : z.im ^ 2 ≤ R₀ ^ 2 := by
        rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz_norm) 2
      have htri : v ^ 2 / 2 ≤ (v - z.re) ^ 2 + z.re ^ 2 := by nlinarith [sq_nonneg (v - 2 * z.re)]
      linarith
    have hmeas : ∀ z, AEStronglyMeasurable (f z) volume := fun z =>
      ((continuous_const.mul (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.sub continuous_const).pow 2).neg).div_const 2))).mul
        (Complex.continuous_ofReal.comp (hcont.log fun v => (hpos v).ne'))).aestronglyMeasurable
    have hint_z0 : Integrable (f z₀) volume := by
      have hbase := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)
      refine (hbase.const_mul (Real.exp (R₀ ^ 2) * (A + A ^ 2 / 2 + 1) * 200)).mono' (hmeas z₀)
        (Eventually.of_forall fun v => ?_)
      dsimp [f]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        have : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
        exact inv_le_one_of_one_le₀ this
      have he := hnorm_exp z₀ (Metric.mem_ball_self zero_lt_one) v
      have hl := hlog v
      have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * ‖Complex.exp (-(((v : ℂ) - z₀) ^ 2) / 2)‖ * |Real.log (awgnM P v)| ≤
          Real.exp (R₀ ^ 2) * (A + A ^ 2 / 2 + 1) * ((1 + v ^ 2) * Real.exp (-(v ^ 2) / 8)) *
            Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
        have ha : (Real.sqrt (2 * Real.pi))⁻¹ * ‖Complex.exp (-(((v : ℂ) - z₀) ^ 2) / 2)‖ ≤
            Real.exp (R₀ ^ 2) * Real.exp (-(v ^ 2) / 4) := by
          calc _ ≤ 1 * (Real.exp (R₀ ^ 2) * Real.exp (-(v ^ 2) / 4)) :=
                mul_le_mul hinv1 he (norm_nonneg _) zero_le_one
            _ = _ := one_mul _
        have hb : A * |v| + A ^ 2 / 2 ≤ (A + A ^ 2 / 2 + 1) * (1 + v ^ 2) := by
          have : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
          nlinarith [sq_nonneg v]
        have hsplit : Real.exp (-(v ^ 2) / 4) = Real.exp (-(v ^ 2) / 8) * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have hc := mul_le_mul ha (hl.trans hb) (abs_nonneg _) (by positivity)
        rw [hsplit] at hc; linarith
      have hexp8 : (1 + v ^ 2) * Real.exp (-(v ^ 2) / 8) ≤ 200 := by
        have h1' : v ^ 2 / 8 ≤ Real.exp (v ^ 2 / 8) := by linarith [Real.add_one_le_exp (v ^ 2 / 8)]
        have h2' := mul_le_mul_of_nonneg_left h1' (Real.exp_pos (-(v ^ 2) / 8)).le
        rw [← Real.exp_add, show -(v ^ 2) / 8 + v ^ 2 / 8 = 0 by ring, Real.exp_zero] at h2'
        have h3' : Real.exp (-(v ^ 2) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
        linarith
      have h2 := mul_le_mul_of_nonneg_left hexp8 (show 0 ≤ Real.exp (R₀ ^ 2) * (A + A ^ 2 / 2 + 1) by positivity)
      have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(1 / 8 : ℝ) * v ^ 2)).le
      linarith
    have hderiv_all : ∀ v : ℝ, ∀ z ∈ ball z₀ 1, HasDerivAt (fun w => f w v) (f' z v) z := by
      intro v z _
      dsimp [f, f']
      have h1 : HasDerivAt (fun w : ℂ => -(((v : ℂ) - w) ^ 2) / 2) ((v : ℂ) - z) z := by
        have ha : HasDerivAt (fun w : ℂ => (v : ℂ) - w) (-1) z := (hasDerivAt_id z).const_sub (v : ℂ)
        have hb := ((ha.pow 2).neg).div_const 2
        refine hb.congr_deriv ?_; norm_num
      have h2 := ((h1.cexp.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ)).mul_const (Real.log (awgnM P v) : ℂ))
      refine h2.congr_deriv ?_; ring
    have hbound_f' : ∀ z ∈ ball z₀ 1, ∀ v : ℝ, ‖f' z v‖ ≤ bound v := by
      intro z hz v
      dsimp [f', bound]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
        have : 1 ≤ Real.sqrt (2 * Real.pi) := Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi])
        exact inv_le_one_of_one_le₀ this
      have hz_norm : ‖z‖ ≤ R₀ := by
        have h1 : ‖z - z₀‖ < 1 := by rwa [Metric.mem_ball, dist_eq_norm] at hz
        have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by
          calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
            _ ≤ _ := norm_add_le _ _
        dsimp [R₀]; linarith
      have hvz : ‖(v : ℂ) - z‖ ≤ |v| + R₀ := by
        calc ‖(v : ℂ) - z‖ ≤ ‖(v : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ = |v| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
          _ ≤ |v| + R₀ := by linarith
      have he := hnorm_exp z hz v
      have hl := hlog v
      have hprod1 : ‖(v : ℂ) - z‖ * ‖Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)‖ ≤
          (|v| + R₀) * (Real.exp (R₀ ^ 2) * Real.exp (-(v ^ 2) / 4)) :=
        mul_le_mul hvz he (norm_nonneg _) (by positivity)
      have hprod2 : (Real.sqrt (2 * Real.pi))⁻¹ * (‖(v : ℂ) - z‖ * ‖Complex.exp (-(((v : ℂ) - z) ^ 2) / 2)‖) ≤
          (|v| + R₀) * (Real.exp (R₀ ^ 2) * Real.exp (-(v ^ 2) / 4)) :=
        (mul_le_mul hinv1 hprod1 (by positivity) zero_le_one).trans_eq (one_mul _)
      have hprod3 := mul_le_mul hprod2 hl (abs_nonneg _) (by positivity)
      linarith
    have hhd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ zero_lt_one)
      (Eventually.of_forall hmeas) hint_z0
      (((continuous_const.mul ((Complex.continuous_ofReal.sub continuous_const).mul
        (Complex.continuous_exp.comp ((((Complex.continuous_ofReal.sub continuous_const).pow 2).neg).div_const 2)))).mul
        (Complex.continuous_ofReal.comp (hcont.log fun v => (hpos v).ne'))).aestronglyMeasurable)
      (Eventually.of_forall fun v z hz => hbound_f' z hz v) hbound_int
      (Eventually.of_forall fun v z hz => hderiv_all v z hz)
    exact hhd.2.differentiableAt
  · intro t
    unfold awgnDivC awgnDiv
    have hint_real : Integrable (fun v : ℝ => gaussPdf (v - t) * Real.log (awgnM P v)) volume :=
      integrable_gaussPdf_mul_quad t (A + A ^ 2 / 2 + 1) (by positivity) hcont.measurable.log (fun v => by
        have h1 := hlog v
        have h2 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
        nlinarith [sq_nonneg v])
    have hcongr : (fun v : ℝ => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        Complex.exp (-(((v : ℂ) - (t : ℂ)) ^ 2) / 2) * (Real.log (awgnM P v) : ℂ)) =
        fun v => Complex.ofRealCLM (gaussPdf (v - t) * Real.log (awgnM P v)) := by
      ext v; simp only [Complex.ofRealCLM_apply]; unfold gaussPdf
      simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_exp, Complex.ofReal_div,
        Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_ofNat]
    rw [hcongr, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_real]
    simp only [Complex.ofRealCLM_apply]; push_cast; ring

/-! ## 2. Complex Log-Taylor & Complex Standardized Poisson Local Limit -/

/-- Complex quadratic Taylor bound for `Complex.log (1 + w)` on `‖w‖ ≤ 1/2`:
    `‖Complex.log (1 + w) - (w - w^2 / 2)‖ ≤ 2 * ‖w‖^3`. -/
lemma complex_log_one_add_sub_quad_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 2) :
    ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖ ≤ 2 * ‖w‖ ^ 3 := by
  let g : ℝ → ℂ := fun t => Complex.log (1 + (t : ℂ) * w) - ((t : ℂ) * w - ((t : ℂ) * w) ^ 2 / 2)
  let g' : ℝ → ℂ := fun t => w * ((t : ℂ) * w) ^ 2 / (1 + (t : ℂ) * w)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt g (g' t) (Icc 0 1) t := by
    intro t ht
    have hre : 0 < (1 + (t : ℂ) * w).re := by
      have h1 : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg w]
      have h2 : |((t : ℂ) * w).re| ≤ 1 / 2 := (Complex.abs_re_le_norm _).trans h1
      simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h2).1]
    have hslit : 1 + (t : ℂ) * w ∈ Complex.slitPlane := Or.inl hre
    have hlin : HasDerivAt (fun s : ℝ => 1 + (s : ℂ) * w) w t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      simpa using (h1.mul_const w).const_add (1 : ℂ)
    have hd1 : HasDerivAt (fun s : ℝ => Complex.log (1 + (s : ℂ) * w)) (w / (1 + (t : ℂ) * w)) t := by
      have hcomp := HasDerivAt.scomp t (Complex.hasDerivAt_log hslit) hlin
      refine hcomp.congr_deriv ?_; simp [smul_eq_mul]; ring
    have hd2 : HasDerivAt (fun s : ℝ => (s : ℂ) * w - ((s : ℂ) * w) ^ 2 / 2)
        (w - (t : ℂ) * w ^ 2) t := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) w t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const w
      have h2 := h1.sub ((h1.pow 2).div_const 2)
      refine h2.congr_deriv ?_; norm_num; ring
    have hne : 1 + (t : ℂ) * w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
    have hne' : 1 + w * (t : ℂ) ≠ 0 := by rwa [mul_comm]
    refine (hd1.sub hd2).hasDerivWithinAt.congr_deriv ?_
    dsimp [g']; field_simp [hne, hne']; ring
  have hbd : ∀ t ∈ Icc (0 : ℝ) 1, ‖g' t‖ ≤ 2 * ‖w‖ ^ 3 := by
    intro t ht
    dsimp [g']
    rw [norm_div, norm_mul, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    have hden : (1 / 2 : ℝ) ≤ ‖1 + (t : ℂ) * w‖ := by
      have h1 : ‖(t : ℂ) * w‖ ≤ 1 / 2 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]; nlinarith [ht.2, norm_nonneg w]
      have h2 := norm_sub_norm_le (1 : ℂ) (-((t : ℂ) * w))
      rw [sub_neg_eq_add, norm_one, norm_neg] at h2; linarith
    have hnum : ‖w‖ * (t * ‖w‖) ^ 2 ≤ ‖w‖ ^ 3 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      calc ‖w‖ * (t * ‖w‖) ^ 2 = t ^ 2 * ‖w‖ ^ 3 := by ring
        _ ≤ 1 * ‖w‖ ^ 3 := mul_le_mul_of_nonneg_right ht2 (by positivity)
        _ = ‖w‖ ^ 3 := one_mul _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg (norm_nonneg w) 3]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc 0 1)
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = Complex.log (1 + w) - (w - w ^ 2 / 2) := by simp [g]
  rw [hg1, hg0, sub_zero, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 - 0), sub_zero, mul_one] at hmvt
  exact hmvt

/-- Exact factorization of `complexPoissonPmf ((r + z / 2)^2) y` relative to `poissonPmf (r^2) y`. -/
lemma complexPoissonPmf_centered_factor {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : ‖z‖ ≤ r) (y : ℕ) :
    let u : ℂ := ((r : ℂ) + z / 2) ^ 2
    let v_y : ℝ := ((y : ℝ) - r ^ 2) / r
    complexPoissonPmf u y = (poissonPmf (r ^ 2) y : ℂ) *
      Complex.exp (2 * ((r ^ 2 + r * v_y : ℝ) : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) -
        (r : ℂ) * z - z ^ 2 / 4) := by
  intro u v_y
  have hy_eq : r ^ 2 + r * v_y = (y : ℝ) := by dsimp [v_y]; field_simp [hr.ne']; ring
  rw [hy_eq]
  have h1z : 1 + z / (2 * (r : ℂ)) ≠ 0 := by
    intro h0
    have hnorm : ‖z / (2 * (r : ℂ))‖ ≤ 1 / 2 := by
      rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_le_iff₀ (by positivity)]
      linarith
    have h1 : 1 ≤ ‖z / (2 * (r : ℂ))‖ := by
      have : z / (2 * (r : ℂ)) = -1 := by
        calc z / (2 * (r : ℂ)) = (1 + z / (2 * (r : ℂ))) - 1 := by ring
          _ = -1 := by rw [h0, zero_sub]
      rw [this, norm_neg, norm_one]
    linarith
  have h1z_eq : (r : ℂ) + z / 2 = (r : ℂ) * (1 + z / (2 * (r : ℂ))) := by
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hrC]
  unfold complexPoissonPmf poissonPmf
  push_cast
  have hexp_pow : Complex.exp (2 * (y : ℂ) * Complex.log (1 + z / (2 * (r : ℂ)))) =
      ((1 + z / (2 * (r : ℂ))) ^ 2) ^ y := by
    rw [show 2 * (y : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) =
        (y : ℕ) * (2 * Complex.log (1 + z / (2 * (r : ℂ)))) by ring,
      Complex.exp_nat_mul, show (2 : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) =
        ((2 : ℕ) : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) by norm_num,
      Complex.exp_nat_mul, Complex.exp_log h1z]
  have hexp_split : Complex.exp (2 * (y : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) - (r : ℂ) * z - z ^ 2 / 4) =
      Complex.exp (2 * (y : ℂ) * Complex.log (1 + z / (2 * (r : ℂ)))) *
        Complex.exp (-((r : ℂ) * z + z ^ 2 / 4)) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hexp_split, hexp_pow]
  have hu_eq : u = (r : ℂ) ^ 2 * (1 + z / (2 * (r : ℂ))) ^ 2 := by
    dsimp [u]; rw [h1z_eq, mul_pow]
  rw [hu_eq, mul_pow]
  have hexp_u : Complex.exp (-((r : ℂ) ^ 2 * (1 + z / (2 * (r : ℂ))) ^ 2)) =
      Complex.exp (-((r : ℂ) ^ 2)) * Complex.exp (-((r : ℂ) * z + z ^ 2 / 4)) := by
    rw [← Complex.exp_add]; congr 1
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp [hrC]; ring
  rw [hexp_u]; ring

/-- Complex standardized Poisson local limit on `closedBall (0 : ℂ) R × [-T, T]`:
    for every `R > 0`, `T > 0`, `ε > 0`, there exists `r₀ ≥ 4 (R + 2)` such that for all `r ≥ r₀`,
    all `z ∈ closedBall (0 : ℂ) R`, and all `y : ℕ` with `|(y - r^2) / r| ≤ T`:
    `‖r * complexPoissonPmf ((r + z / 2)^2) y - (2π)^{-1/2} exp(-(((y - r^2)/r) - z)^2 / 2)‖ ≤ ε`. -/
theorem complex_poisson_local_limit {R T ε : ℝ} (hR : 0 < R) (hT : 0 < T) (hε : 0 < ε) :
    ∃ r₀ : ℝ, 4 * (R + 2) ≤ r₀ ∧
      ∀ {r : ℝ}, r₀ ≤ r → ∀ z ∈ closedBall (0 : ℂ) R, ∀ y : ℕ,
        |((y : ℝ) - r ^ 2) / r| ≤ T →
        let v_y : ℝ := ((y : ℝ) - r ^ 2) / r
        ‖(r : ℂ) * complexPoissonPmf (((r : ℂ) + z / 2) ^ 2) y -
          ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(((v_y : ℂ) - z) ^ 2) / 2)‖ ≤ ε := by
  set M_exp : ℝ := Real.exp (R * T + R ^ 2 / 2 + 1)
  have hMe_pos : 0 < M_exp := by positivity
  obtain ⟨B_st, hBst_16, hst⟩ := stirling_poisson_local_limit (T := T) (X := 0)
    (ε := min (ε / (2 * M_exp)) (1 / 2)) hT.le le_rfl (by positivity)
  set C_err : ℝ := 2 * R ^ 3 + R ^ 2 * T + 1
  have hCerr_pos : 0 < C_err := by positivity
  set r₀ : ℝ := max (max (4 * (R + 2)) (Real.sqrt B_st + 1)) (4 * C_err * M_exp / ε + 4 * C_err + 1)
  refine ⟨r₀, (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro r hr z hz y hvy
  dsimp only
  set v_y : ℝ := ((y : ℝ) - r ^ 2) / r
  have hr_R : 4 * (R + 2) ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr
  have hr_B : B_st ≤ r ^ 2 := by
    have h1 : Real.sqrt B_st ≤ r := by linarith [((le_max_right _ _).trans (le_max_left _ _)).trans hr]
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
    rwa [Real.sq_sqrt (by linarith)] at h2
  have hr_err : 4 * C_err * M_exp / ε + 4 * C_err + 1 ≤ r := (le_max_right _ _).trans hr
  have hr_pos : 0 < r := by linarith
  have hz_norm : ‖z‖ ≤ R := by simpa using mem_closedBall_iff_norm.mp hz
  have hfac := complexPoissonPmf_centered_factor hr_pos (by linarith : ‖z‖ ≤ r) y
  -- Let `E := 2 (r^2 + r v_y) log(1 + z / (2 r)) - r z - z^2 / 4` and `L := z * v_y - z^2 / 2`:
  set E : ℂ := 2 * ((r ^ 2 + r * v_y : ℝ) : ℂ) * Complex.log (1 + z / (2 * (r : ℂ))) -
    (r : ℂ) * z - z ^ 2 / 4
  set L : ℂ := z * (v_y : ℂ) - z ^ 2 / 2
  have hEL : ‖E - L‖ ≤ C_err / r := by
    set w : ℂ := z / (2 * (r : ℂ))
    have hw_norm : ‖w‖ ≤ 1 / 2 := by
      dsimp [w]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        div_le_iff₀ (by positivity)]; linarith
    have hq := complex_log_one_add_sub_quad_le hw_norm
    have hrew : E - L = 2 * ((r ^ 2 + r * v_y : ℝ) : ℂ) * (Complex.log (1 + w) - (w - w ^ 2 / 2)) -
        z ^ 2 * (v_y : ℂ) / (4 * (r : ℂ)) := by
      dsimp [E, L, w]
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
      push_cast; field_simp [hrC]; ring
    rw [hrew]
    have h1 : ‖2 * ((r ^ 2 + r * v_y : ℝ) : ℂ) * (Complex.log (1 + w) - (w - w ^ 2 / 2))‖ ≤
        R ^ 3 / r + R ^ 3 * T / r ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
      have hw3 : ‖w‖ ^ 3 ≤ R ^ 3 / (8 * r ^ 3) := by
        dsimp [w]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_norm 3) (by positivity)
      have habs : |r ^ 2 + r * v_y| ≤ r ^ 2 + r * T := by
        have h1' := abs_add_le (r ^ 2) (r * v_y)
        rw [abs_of_nonneg (sq_nonneg r), abs_mul, abs_of_pos hr_pos] at h1'
        nlinarith [hvy]
      calc 2 * |r ^ 2 + r * v_y| * ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖
          ≤ 2 * (r ^ 2 + r * T) * (2 * (R ^ 3 / (8 * r ^ 3))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num))
              (hq.trans (mul_le_mul_of_nonneg_left hw3 (by norm_num))) (norm_nonneg _) (by positivity)
        _ = R ^ 3 / (2 * r) + R ^ 3 * T / (2 * r ^ 2) := by field_simp [hr_pos.ne']; ring
        _ ≤ R ^ 3 / r + R ^ 3 * T / r ^ 2 := by
            have ha : 0 ≤ R ^ 3 / r := by positivity
            have hb : 0 ≤ R ^ 3 * T / r ^ 2 := by positivity
            have hc : R ^ 3 / (2 * r) = (R ^ 3 / r) / 2 := by ring
            have hd : R ^ 3 * T / (2 * r ^ 2) = (R ^ 3 * T / r ^ 2) / 2 := by ring
            linarith
    have h2 : ‖z ^ 2 * (v_y : ℂ) / (4 * (r : ℂ))‖ ≤ R ^ 2 * T / (4 * r) := by
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      exact div_le_div_of_nonneg_right
        (mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2) hvy (abs_nonneg _) (by positivity))
        (by positivity)
    have h3 : R ^ 3 * T / r ^ 2 ≤ R ^ 2 * T / (2 * r) := by
      have hRr : 2 * R ≤ r := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hpos : 0 ≤ R ^ 2 * T * r := by positivity
      nlinarith [hRr, hpos]
    have h4 : R ^ 3 / r + R ^ 3 * T / r ^ 2 + R ^ 2 * T / (4 * r) ≤ C_err / r := by
      have h5 : R ^ 3 / r + R ^ 2 * T / (2 * r) + R ^ 2 * T / (4 * r) = (R ^ 3 + (3 / 4 : ℝ) * R ^ 2 * T) / r := by ring
      have h6 : (R ^ 3 + (3 / 4 : ℝ) * R ^ 2 * T) / r ≤ C_err / r :=
        div_le_div_of_nonneg_right (by dsimp [C_err]; nlinarith [pow_nonneg hR.le 3, mul_nonneg (sq_nonneg R) hT.le]) hr_pos.le
      linarith
    exact (norm_sub_le _ _).trans (by linarith)
  have hEL_le1 : ‖E - L‖ ≤ 1 := hEL.trans (by
    rw [div_le_one hr_pos]
    have hnn : 0 ≤ 4 * C_err * M_exp / ε := by positivity
    linarith [hr_err, hnn, hCerr_pos])
  -- `‖exp E - exp L‖ = ‖exp L‖ * ‖exp(E - L) - 1‖ ≤ M_exp * (2 * ‖E - L‖) ≤ ε / 2`!
  have hL_norm : ‖Complex.exp L‖ ≤ M_exp := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have h1 : L.re ≤ ‖L‖ := Complex.re_le_norm L
    have h2 : ‖L‖ ≤ R * T + R ^ 2 / 2 := by
      dsimp [L]
      calc ‖z * (v_y : ℂ) - z ^ 2 / 2‖
          ≤ ‖z * (v_y : ℂ)‖ + ‖z ^ 2 / 2‖ := norm_sub_le _ _
        _ = ‖z‖ * |v_y| + ‖z‖ ^ 2 / 2 := by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, norm_pow, Complex.norm_ofNat]
        _ ≤ R * T + R ^ 2 / 2 := by
            have ha := mul_le_mul hz_norm hvy (abs_nonneg _) hR.le
            have hb : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
            linarith
    linarith
  have hexp_diff : ‖Complex.exp E - Complex.exp L‖ ≤ 2 * M_exp * (C_err / r) := by
    have hrew : Complex.exp E - Complex.exp L = Complex.exp L * (Complex.exp (E - L) - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add, add_sub_cancel]
    rw [hrew, norm_mul]
    have h1 := Complex.norm_exp_sub_one_le (by linarith : ‖E - L‖ ≤ 1)
    -- `‖exp(E - L) - 1‖ ≤ 2 * ‖E - L‖` for `‖E - L‖ ≤ 1`:
    calc ‖Complex.exp L‖ * ‖Complex.exp (E - L) - 1‖
        ≤ M_exp * (2 * ‖E - L‖) := mul_le_mul hL_norm h1 (norm_nonneg _) hMe_pos.le
      _ ≤ M_exp * (2 * (C_err / r)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEL (by norm_num)) hMe_pos.le
      _ = 2 * M_exp * (C_err / r) := by ring
  -- Real Stirling at `B = r^2, x = 0`: `|r * poissonPmf (r^2) y - gaussPdf v_y| ≤ ε / (2 * M_exp)`!
  have hty_neg : |(r ^ 2 - (y : ℝ)) / Real.sqrt (r ^ 2)| ≤ T := by
    rw [Real.sqrt_sq hr_pos.le]
    have : (r ^ 2 - (y : ℝ)) / r = -v_y := by dsimp [v_y]; ring
    rw [this, abs_neg]; exact hvy
  have hst0 := (hst hr_B (x := 0) (by simp) y hty_neg).2
  simp only [zero_mul, sub_zero, Real.sqrt_sq hr_pos.le] at hst0
  have hφ_eq : gaussPdf ((r ^ 2 - (y : ℝ)) / r) = gaussPdf v_y := by
    unfold gaussPdf; congr 2; dsimp [v_y]; ring
  rw [hφ_eq] at hst0
  have hgauss_C : ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(((v_y : ℂ) - z) ^ 2) / 2) =
      (gaussPdf v_y : ℂ) * Complex.exp L := by
    unfold gaussPdf; dsimp [L]; push_cast
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  rw [hfac, ← mul_assoc, hgauss_C]
  have hsplit : ((r : ℂ) * (poissonPmf (r ^ 2) y : ℂ)) * Complex.exp E - (gaussPdf v_y : ℂ) * Complex.exp L =
      ((r * poissonPmf (r ^ 2) y - gaussPdf v_y : ℝ) : ℂ) * Complex.exp L +
      ((r * poissonPmf (r ^ 2) y : ℝ) : ℂ) * (Complex.exp E - Complex.exp L) := by
    push_cast; ring
  rw [hsplit]
  have hterm1 : ‖((r * poissonPmf (r ^ 2) y - gaussPdf v_y : ℝ) : ℂ) * Complex.exp L‖ ≤ ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |r * poissonPmf (r ^ 2) y - gaussPdf v_y| * ‖Complex.exp L‖
        ≤ (ε / (2 * M_exp)) * M_exp := mul_le_mul (hst0.trans (min_le_left _ _)) hL_norm (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp [hMe_pos.ne']
  have hterm2 : ‖((r * poissonPmf (r ^ 2) y : ℝ) : ℂ) * (Complex.exp E - Complex.exp L)‖ ≤ ε / 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hr_pos.le (poissonPmf_nonneg (sq_nonneg r) y))]
    have hrp_le : r * poissonPmf (r ^ 2) y ≤ 1 := by
      have hφ1 : gaussPdf v_y ≤ 1 / 2 := by
        unfold gaussPdf
        have h1 : Real.exp (-(v_y ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v_y])
        have h2 : 2 ≤ Real.sqrt (2 * Real.pi) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]; linarith [Real.two_le_pi]
        have h3 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 / 2 := by
          rw [one_div]; exact inv_anti₀ (by norm_num) h2
        calc (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(v_y ^ 2) / 2)
            ≤ (1 / 2) * 1 := mul_le_mul h3 h1 (Real.exp_pos _).le (by norm_num)
          _ = 1 / 2 := mul_one _
      have hst_half : |r * poissonPmf (r ^ 2) y - gaussPdf v_y| ≤ 1 / 2 := hst0.trans (min_le_right _ _)
      linarith [(abs_le.mp hst_half).2]
    have h4 : 2 * M_exp * (C_err / r) ≤ ε / 2 := by
      have h1 : 4 * C_err * M_exp / ε ≤ r := by linarith
      have h2 : 4 * C_err * M_exp ≤ r * ε := (div_le_iff₀ hε).mp h1
      rw [mul_div_assoc', div_le_iff₀ hr_pos]; linarith
    calc r * poissonPmf (r ^ 2) y * ‖Complex.exp E - Complex.exp L‖
        ≤ 1 * (2 * M_exp * (C_err / r)) := mul_le_mul hrp_le hexp_diff (norm_nonneg _) zero_le_one
      _ ≤ ε / 2 := by linarith
  exact (norm_add_le _ _).trans (by linarith)

/-! ## 3. Centered Empirical Prior & Complex Analytic Centered Poisson KKT Gap -/

/-- Centered empirical prior `P_opt` on `[-a, a]` associated with `opt : ShamaiOptimizer (b^2) (2 a b + a^2)`. -/
noncomputable def centeredPrior {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) : ProbabilityMeasure ℝ :=
  ⟨∑ i : Fin opt.k, ENNReal.ofReal (opt.w.pmf i) •
    Measure.dirac (intensityToCentered b a (opt.pts i)), by
    refine ⟨?_⟩
    have hsum : ∀ s : Finset (Fin opt.k),
        (∑ i ∈ s, ENNReal.ofReal (opt.w.pmf i) • Measure.dirac (intensityToCentered b a (opt.pts i))) univ =
        ENNReal.ofReal (∑ i ∈ s, opt.w.pmf i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi, Measure.coe_add, Pi.add_apply, ih, Finset.sum_insert hi,
          Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
          Set.indicator_univ, Pi.one_apply, mul_one,
          ENNReal.ofReal_add (opt.w.nonneg i) (Finset.sum_nonneg fun j _ => opt.w.nonneg j)]
    rw [hsum Finset.univ, opt.w.sum_one, ENNReal.ofReal_one]⟩

/-- Standardized Poisson mixture ratio `M_{r, P}(v) = ∑_i w_i exp(ℓ_r(t_i, v))`. -/
noncomputable def poissonM {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (v : ℝ) : ℝ :=
  let r := b + a / 2
  ∑ i : Fin opt.k, opt.w.pmf i * Real.exp (poissonStdLLR r (intensityToCentered b a (opt.pts i)) v)

/-- Exact ratio identity: `opt.optQ y = poissonPmf (r^2) y * poissonM opt ((y - r^2) / r)`. -/
lemma optQ_eq_poissonPmf_mul_poissonM {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (y : ℕ) :
    let r := b + a / 2
    opt.optQ y = poissonPmf (r ^ 2) y * poissonM opt (((y : ℝ) - r ^ 2) / r) := by
  intro r
  have hr_pos : 0 < r := by dsimp [r]; linarith
  unfold ShamaiOptimizer.optQ outputPmf poissonM
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set t := intensityToCentered b a (opt.pts i)
  have ht_mem := intensityToCentered_mem hb.le ha (opt.pts_mem i).1 (opt.pts_mem i).2
  have hu_eq : opt.pts i + b ^ 2 = (r + t / 2) ^ 2 := by
    have h1 := centeredToIntensity_intensityToCentered (b := b) (a := a) hb.le (opt.pts_mem i).1
    dsimp [t, centeredToIntensity] at h1 ⊢
    dsimp [r]; linarith
  have h1t_pos : 0 < 1 + t / (2 * r) := by
    have : 0 < r + t / 2 := by dsimp [r]; linarith [ht_mem.1]
    have hrew : 1 + t / (2 * r) = (r + t / 2) / r := by field_simp [hr_pos.ne']
    rw [hrew]; exact div_pos this hr_pos
  have hrat : poissonPmf ((r + t / 2) ^ 2) y =
      poissonPmf (r ^ 2) y * Real.exp (poissonStdLLR r t (((y : ℝ) - r ^ 2) / r)) := by
    unfold poissonPmf poissonStdLLR
    have hy_eq : r ^ 2 + r * (((y : ℝ) - r ^ 2) / r) = (y : ℝ) := by field_simp [hr_pos.ne']; ring
    rw [hy_eq]
    have hexp_split : Real.exp (2 * (y : ℝ) * Real.log (1 + t / (2 * r)) - r * t - t ^ 2 / 4) =
        Real.exp (2 * (y : ℝ) * Real.log (1 + t / (2 * r))) * Real.exp (-(r * t + t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hexp_split]
    have hexp_pow : Real.exp (2 * (y : ℝ) * Real.log (1 + t / (2 * r))) =
        ((1 + t / (2 * r)) ^ 2) ^ y := by
      rw [show 2 * (y : ℝ) * Real.log (1 + t / (2 * r)) = (y : ℕ) * (2 * Real.log (1 + t / (2 * r))) by ring,
        Real.exp_nat_mul, show (2 : ℝ) * Real.log (1 + t / (2 * r)) = ((2 : ℕ) : ℝ) * Real.log (1 + t / (2 * r)) by norm_num,
        Real.exp_nat_mul, Real.exp_log h1t_pos]
    rw [hexp_pow]
    have hu_fac : (r + t / 2) ^ 2 = r ^ 2 * (1 + t / (2 * r)) ^ 2 := by field_simp [hr_pos.ne']
    rw [hu_fac, mul_pow]
    have hexp_u : Real.exp (-(r ^ 2 * (1 + t / (2 * r)) ^ 2)) =
        Real.exp (-(r ^ 2)) * Real.exp (-(r * t + t ^ 2 / 4)) := by
      rw [← Real.exp_add]; congr 1; field_simp [hr_pos.ne']; ring
    rw [hexp_u]; ring
  rw [hu_eq, hrat]; ring

/-- Uniform linear envelope `|log (poissonM opt v)| ≤ (2 a + 1) * (1 + |v|)` for `r = b + a/2 ≥ 2 a`. -/
lemma poissonM_log_linear_bound {b a : ℝ} (hb : 0 < b) (ha : 0 < a) (hba : 2 * a ≤ b + a / 2)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (v : ℝ) :
    0 < poissonM opt v ∧
    |Real.log (poissonM opt v)| ≤ (2 * a + 2 * a ^ 2 + 1) * (1 + |v|) := by
  set r := b + a / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hllr_bd : ∀ i : Fin opt.k,
      |poissonStdLLR r (intensityToCentered b a (opt.pts i)) v| ≤ (2 * a + 2 * a ^ 2 + 1) * (1 + |v|) := by
    intro i
    set t := intensityToCentered b a (opt.pts i)
    have ht_mem := intensityToCentered_mem hb.le ha (opt.pts_mem i).1 (opt.pts_mem i).2
    have ht_abs : |t| ≤ a := abs_le.mpr ht_mem
    have hδ : |t / (2 * r)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]; linarith
    have hq := abs_log_one_add_sub_quad_le hδ
    have hrew : poissonStdLLR r t v =
        t * v - t ^ 2 / 2 + 2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2)) -
        t ^ 2 * v / (4 * r) := by
      unfold poissonStdLLR; field_simp [hr_pos.ne']; ring
    rw [hrew]
    have h1 : |t * v - t ^ 2 / 2| ≤ a * |v| + a ^ 2 / 2 := by
      calc |t * v - t ^ 2 / 2| ≤ |t * v| + |t ^ 2 / 2| := abs_sub _ _
        _ = |t| * |v| + t ^ 2 / 2 := by rw [abs_mul, abs_div, abs_of_nonneg (sq_nonneg t), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ a * |v| + a ^ 2 / 2 := by
            have ha1 := mul_le_mul_of_nonneg_right ht_abs (abs_nonneg v)
            have ha2 : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
            linarith
    have h2 : |2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2))| ≤
        (a ^ 2 / 4 + a / 4) * (1 + |v|) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have ht3 : |t / (2 * r)| ^ 3 ≤ a ^ 3 / (8 * r ^ 3) := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht_abs 3) (by positivity)
      have habs : |r ^ 2 + r * v| ≤ r ^ 2 + r * |v| := by
        have h1' := abs_add_le (r ^ 2) (r * v)
        rwa [abs_of_nonneg (sq_nonneg r), abs_mul, abs_of_pos hr_pos] at h1'
      have hterm1 : a ^ 3 / (4 * r) ≤ a ^ 2 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg a]
      have hterm2 : a ^ 3 / (4 * r ^ 2) ≤ a / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : a ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ ha.le (by linarith) 2
        nlinarith [ha]
      calc 2 * |r ^ 2 + r * v| * |Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2)|
          ≤ 2 * (r ^ 2 + r * |v|) * (a ^ 3 / (8 * r ^ 3)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hq.trans ht3) (abs_nonneg _) (by positivity)
        _ = a ^ 3 / (4 * r) + (a ^ 3 / (4 * r ^ 2)) * |v| := by field_simp [hr_pos.ne']; ring
        _ ≤ a ^ 2 / 4 + (a / 4) * |v| := add_le_add hterm1 (mul_le_mul_of_nonneg_right hterm2 (abs_nonneg v))
        _ ≤ (a ^ 2 / 4 + a / 4) * (1 + |v|) := by nlinarith [abs_nonneg v, sq_nonneg a, ha]
    have h3 : |t ^ 2 * v / (4 * r)| ≤ a * |v| := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by positivity : 0 < 4 * r)]
      have ht2 : t ^ 2 ≤ a ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
      rw [div_le_iff₀ (by positivity)]
      have h2ar : 2 * a ≤ r := hba
      have h1' : t ^ 2 * |v| ≤ a ^ 2 * |v| := mul_le_mul_of_nonneg_right ht2 (abs_nonneg v)
      have h2' : a ^ 2 ≤ a * (4 * r) := by nlinarith [ha, h2ar]
      have h3' : a ^ 2 * |v| ≤ a * |v| * (4 * r) := by
        calc a ^ 2 * |v| ≤ (a * (4 * r)) * |v| := mul_le_mul_of_nonneg_right h2' (abs_nonneg v)
          _ = a * |v| * (4 * r) := by ring
      exact h1'.trans h3'
    have htri : |t * v - t ^ 2 / 2 +
        2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2)) -
        t ^ 2 * v / (4 * r)| ≤
        |t * v - t ^ 2 / 2| +
        |2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2))| +
        |t ^ 2 * v / (4 * r)| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum : (a * |v| + a ^ 2 / 2) + (a ^ 2 / 4 + a / 4) * (1 + |v|) + a * |v| ≤
        (2 * a + 2 * a ^ 2 + 1) * (1 + |v|) := by
      have hsub : (2 * a + 2 * a ^ 2 + 1) * (1 + |v|) -
          ((a * |v| + a ^ 2 / 2) + (a ^ 2 / 4 + a / 4) * (1 + |v|) + a * |v|) =
          (7 / 4 * a + 5 / 4 * a ^ 2 + 1) + (7 / 4 * a ^ 2 + 1 - 1 / 4 * a) * |v| := by ring
      have hnn1 : 0 ≤ 7 / 4 * a + 5 / 4 * a ^ 2 + 1 := by positivity
      have hnn2 : 0 ≤ 7 / 4 * a ^ 2 + 1 - 1 / 4 * a := by nlinarith [sq_nonneg (a - 1 / 2)]
      nlinarith [abs_nonneg v, hsub, hnn1, hnn2]
    linarith [htri, h1, h2, h3, hsum]
  set K : ℝ := (2 * a + 2 * a ^ 2 + 1) * (1 + |v|)
  have hlo : Real.exp (-K) ≤ poissonM opt v := by
    unfold poissonM
    calc Real.exp (-K) = ∑ i : Fin opt.k, opt.w.pmf i * Real.exp (-K) := by
          rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
      _ ≤ ∑ i : Fin opt.k, opt.w.pmf i * Real.exp (poissonStdLLR r (intensityToCentered b a (opt.pts i)) v) :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (abs_le.mp (hllr_bd i)).1) (opt.w.nonneg i)
  have hhi : poissonM opt v ≤ Real.exp K := by
    unfold poissonM
    calc ∑ i : Fin opt.k, opt.w.pmf i * Real.exp (poissonStdLLR r (intensityToCentered b a (opt.pts i)) v)
        ≤ ∑ i : Fin opt.k, opt.w.pmf i * Real.exp K :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (abs_le.mp (hllr_bd i)).2) (opt.w.nonneg i)
      _ = Real.exp K := by rw [← Finset.sum_mul, opt.w.sum_one, one_mul]
  have hpos : 0 < poissonM opt v := lt_of_lt_of_le (Real.exp_pos _) hlo
  refine ⟨hpos, ?_⟩
  have h1 := Real.log_le_log (Real.exp_pos _) hlo
  have h2 := Real.log_le_log hpos hhi
  rw [Real.log_exp] at h1 h2
  exact abs_le.mpr ⟨h1, h2⟩

/-- Complex analytic extension of `poissonCenteredKKT opt` on `closedBall (0 : ℂ) R`. -/
noncomputable def poissonCenteredKKTC {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (z : ℂ) : ℂ :=
  let r := b + a / 2
  let u : ℂ := ((r : ℂ) + z / 2) ^ 2
  u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) -
    (∑' y : ℕ, complexPoissonPmf u y * (Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℂ)) -
    (dtpcCapNats (b ^ 2) (2 * a * b + a ^ 2) (2 * a * b + a ^ 2) : ℂ)

/-- Real-axis agreement: whenever `0 < b + a / 2 + t / 2`,
    `poissonCenteredKKTC opt (t : ℂ) = (poissonCenteredKKT opt t : ℂ)`. -/
lemma poissonCenteredKKTC_real_eq {b a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) {t : ℝ} (ht : 0 < b + a / 2 + t / 2) :
    poissonCenteredKKTC opt (t : ℂ) = (poissonCenteredKKT opt t : ℂ) := by
  set r := b + a / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hrt_pos : 0 < r + t / 2 := ht
  set u : ℝ := (r + t / 2) ^ 2
  have hu_pos : 0 < u := sq_pos_of_pos hrt_pos
  have hu_eq : centeredToIntensity b a t + b ^ 2 = u := by
    unfold centeredToIntensity; dsimp [u, r]; ring
  unfold poissonCenteredKKTC poissonCenteredKKT
  dsimp only
  have huC : (((r : ℂ) + (t : ℂ) / 2) ^ 2) = (u : ℂ) := by dsimp [u]; push_cast; ring
  change (((r : ℂ) + (t : ℂ) / 2) ^ 2) * Complex.log ((((r : ℂ) + (t : ℂ) / 2) ^ 2) / ((r : ℂ) ^ 2)) -
      (((r : ℂ) + (t : ℂ) / 2) ^ 2) + ((r : ℂ) ^ 2) -
      (∑' y : ℕ, complexPoissonPmf (((r : ℂ) + (t : ℂ) / 2) ^ 2) y *
        (Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℂ)) -
      (dtpcCapNats (b ^ 2) (2 * a * b + a ^ 2) (2 * a * b + a ^ 2) : ℂ) = _
  rw [huC]
  have hlogC : Complex.log ((u : ℂ) / ((r : ℂ) ^ 2)) = ((Real.log (u / r ^ 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_log (div_pos hu_pos (sq_pos_of_pos hr_pos)).le]
  rw [hlogC]
  have htsumC : ∑' y : ℕ, complexPoissonPmf (u : ℂ) y * (Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℂ) =
      ((∑' y : ℕ, poissonPmf u y * Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1; ext y
    have hpC : complexPoissonPmf (u : ℂ) y = (poissonPmf u y : ℂ) := by
      unfold complexPoissonPmf poissonPmf; push_cast; ring
    rw [hpC, Complex.ofReal_mul]
  rw [htsumC, hu_eq]
  -- Match the real part with `poissonKL u opt.optQ`:
  have hreal : u * Real.log (u / r ^ 2) - u + r ^ 2 -
      ∑' y : ℕ, poissonPmf u y * Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) = poissonKL u opt.optQ := by
    have hpt : ∀ y : ℕ, Real.log (poissonPmf u y / opt.optQ y) =
        (r ^ 2 - u) + (y : ℝ) * Real.log (u / r ^ 2) - Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) := by
      intro y
      have hq := optQ_eq_poissonPmf_mul_poissonM hb ha opt y
      have hp_u : 0 < poissonPmf u y := poissonPmf_pos hu_pos y
      have hp_r : 0 < poissonPmf (r ^ 2) y := poissonPmf_pos (sq_pos_of_pos hr_pos) y
      have hq_pos : 0 < opt.optQ y := opt.optQ_pos (sq_nonneg b) (by nlinarith) y
      have hM_pos : 0 < poissonM opt (((y : ℝ) - r ^ 2) / r) := by
        have : 0 < poissonPmf (r ^ 2) y * poissonM opt (((y : ℝ) - r ^ 2) / r) := hq ▸ hq_pos
        exact pos_of_mul_pos_right this hp_r.le
      have hrat : poissonPmf u y / poissonPmf (r ^ 2) y = Real.exp (r ^ 2 - u) * (u / r ^ 2) ^ y := by
        unfold poissonPmf
        rw [div_pow]
        have hfac : (y.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero y)
        have hrpow : (r ^ 2) ^ y ≠ 0 := pow_ne_zero y (sq_pos_of_pos hr_pos).ne'
        have hexp : Real.exp (-u) / Real.exp (-(r ^ 2)) = Real.exp (r ^ 2 - u) := by
          rw [← Real.exp_sub]; congr 1; ring
        rw [← hexp]; field_simp [hfac, hrpow, (Real.exp_pos (-(r ^ 2))).ne']
      have hdiv : poissonPmf u y / opt.optQ y =
          (poissonPmf u y / poissonPmf (r ^ 2) y) / poissonM opt (((y : ℝ) - r ^ 2) / r) := by
        rw [hq, div_div]
      rw [hdiv, Real.log_div (div_pos hp_u hp_r).ne' hM_pos.ne', hrat,
        Real.log_mul (Real.exp_pos _).ne' (pow_pos (div_pos hu_pos (sq_pos_of_pos hr_pos)) y).ne',
        Real.log_exp, Real.log_pow]
    have hsum_kl : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y)) := by
      have h1 := (opt.poissonKL_eq_digamma_sub_logRatio (sq_nonneg b) (by nlinarith) hu_pos.le).1
      have h3 : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / digammaWeight y)) :=
        (lemma2_part2_digamma_KL hu_pos).summable
      have h4 := h3.sub h1
      have h5 : Summable (fun y : ℕ => poissonPmf u y * dtpcCapNats (b ^ 2) (2 * a * b + a ^ 2) (2 * a * b + a ^ 2)) :=
        (poissonPmf_hasSum_one hu_pos.le).summable.mul_right _
      refine (h4.add h5).congr fun y => ?_
      unfold ShamaiOptimizer.logRatio ShamaiOptimizer.rescaledQ
      have hp : 0 < poissonPmf u y := poissonPmf_pos hu_pos y
      have hq : 0 < opt.optQ y := opt.optQ_pos (sq_nonneg b) (by nlinarith) y
      have hd : 0 < digammaWeight y := digammaWeight_pos y
      rw [Real.log_div hp.ne' hq.ne', Real.log_div hp.ne' hd.ne',
        Real.log_div (mul_pos (Real.exp_pos _) hq).ne' hd.ne',
        Real.log_mul (Real.exp_pos _).ne' hq.ne', Real.log_exp]; ring
    have hoptQ_hasSum : HasSum opt.optQ 1 := by
      unfold ShamaiOptimizer.optQ outputPmf
      have h := hasSum_sum (s := Finset.univ) fun (i : Fin opt.k) _ =>
        (poissonPmf_hasSum_one (add_nonneg (opt.pts_mem i).1 (sq_nonneg b))).mul_left (opt.w.pmf i)
      simpa [opt.w.sum_one] using h
    have hkl_def : poissonKL u opt.optQ = ∑' y : ℕ, poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y) := by
      have hrel : HasSum (fun y : ℕ => relativeTerm (poissonPmf u y) (opt.optQ y))
          ((∑' y : ℕ, poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y)) - 1 + 1) := by
        refine ((hsum_kl.hasSum.sub (poissonPmf_hasSum_one hu_pos.le)).add hoptQ_hasSum).congr_fun fun y => ?_
        unfold relativeTerm
        rw [Real.log_div (poissonPmf_pos hu_pos y).ne' (opt.optQ_pos (sq_nonneg b) (by nlinarith) y).ne']
      rw [sub_add_cancel] at hrel; exact hrel.tsum_eq
    have hsum1 : HasSum (fun y : ℕ => poissonPmf u y * (r ^ 2 - u)) (r ^ 2 - u) := by
      simpa using (poissonPmf_hasSum_one hu_pos.le).mul_right (r ^ 2 - u)
    have hsum2 : HasSum (fun y : ℕ => poissonPmf u y * ((y : ℝ) * Real.log (u / r ^ 2))) (u * Real.log (u / r ^ 2)) :=
      ((poissonPmf_hasSum_mean hu_pos.le).mul_right (Real.log (u / r ^ 2))).congr_fun fun y => by ring
    have hsum_M : Summable (fun y : ℕ => poissonPmf u y * Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r))) := by
      refine ((hsum1.summable.add hsum2.summable).sub hsum_kl).congr fun y => ?_
      rw [hpt y]; ring
    have htot : HasSum (fun y : ℕ => poissonPmf u y * Real.log (poissonPmf u y / opt.optQ y))
        ((r ^ 2 - u) + u * Real.log (u / r ^ 2) -
          ∑' y : ℕ, poissonPmf u y * Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r))) :=
      ((hsum1.add hsum2).sub hsum_M.hasSum).congr_fun fun y => by rw [hpt y]; ring
    rw [hkl_def, htot.tsum_eq]; ring
  rw [← hreal]; push_cast; ring

/-- Analyticity of `poissonCenteredKKTC opt` on `closedBall (0 : ℂ) R` for `r = b + a/2 ≥ 4 (R + a + 2)`. -/
lemma poissonCenteredKKTC_analytic {R b a : ℝ} (hR : 0 < R) (hb : 0 < b) (ha : 0 < a)
    (hr : 4 * (R + a + 2) ≤ b + a / 2)
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) :
    AnalyticOnNhd ℂ (poissonCenteredKKTC opt) (closedBall (0 : ℂ) R) := by
  set r := b + a / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hba : 2 * a ≤ b + a / 2 := by dsimp [r] at hr; linarith [hr, hR, ha]
  -- Show differentiability on the open disk `ball (0 : ℂ) (R + 1)` via Weierstrass M-test:
  have hdiff : DifferentiableOn ℂ (poissonCenteredKKTC opt) (ball (0 : ℂ) (R + 1)) := by
    have hopen : IsOpen (ball (0 : ℂ) (R + 1)) := isOpen_ball
    intro z hz
    have hz_norm : ‖z‖ < R + 1 := by simpa using Metric.mem_ball.mp hz
    -- Part 1: `u * log(u / r^2) - u + r^2` is differentiable at `z` since `Re(u / r^2) > 0`:
    have hu_diff : DifferentiableAt ℂ (fun w : ℂ => (((r : ℂ) + w / 2) ^ 2) *
        Complex.log ((((r : ℂ) + w / 2) ^ 2) / (r ^ 2 : ℂ)) - (((r : ℂ) + w / 2) ^ 2) + (r ^ 2 : ℂ)) z := by
      have hu : DifferentiableAt ℂ (fun w : ℂ => ((r : ℂ) + w / 2) ^ 2) z := by fun_prop
      have hslit : (((r : ℂ) + z / 2) ^ 2) / (r ^ 2 : ℂ) ∈ Complex.slitPlane := by
        left
        have hrew : (((r : ℂ) + z / 2) ^ 2) / (r ^ 2 : ℂ) = (1 + z / (2 * (r : ℂ))) ^ 2 := by
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          field_simp [hrC]
        rw [hrew]
        set w : ℂ := z / (2 * (r : ℂ))
        have hw : ‖w‖ ≤ 1 / 4 := by
          dsimp [w]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            div_le_iff₀ (by positivity)]; linarith
        have hre : ((1 + w) ^ 2).re = (1 + w.re) ^ 2 - w.im ^ 2 := by simp [sq, Complex.mul_re, Complex.mul_im]
        rw [hre]
        have hwr : |w.re| ≤ 1 / 4 := (Complex.abs_re_le_norm w).trans hw
        have hwi : |w.im| ≤ 1 / 4 := (Complex.abs_im_le_norm w).trans hw
        have h1 : (3 / 4 : ℝ) ≤ 1 + w.re := by linarith [(abs_le.mp hwr).1]
        have h2 : w.im ^ 2 ≤ (1 / 4) ^ 2 := by rw [← sq_abs w.im]; exact pow_le_pow_left₀ (abs_nonneg _) hwi 2
        nlinarith
      exact (hu.mul ((hu.div_const _).clog hslit)).sub hu |>.add (differentiableAt_const _)
    -- Part 2: `∑' y, complexPoissonPmf ((r + w/2)^2) y * log(poissonM opt v_y)` is differentiable on `ball 0 (R + 1)`!
    set K_M : ℝ := 2 * a + 2 * a ^ 2 + 1
    set U_max : ℝ := (r + (R + 1) / 2) ^ 2 + ((R + 1) / 2) ^ 2
    have hU_nn : 0 ≤ U_max := by positivity
    let f_y : ℕ → ℂ → ℂ := fun y w =>
      complexPoissonPmf (((r : ℂ) + w / 2) ^ 2) y * (Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℂ)
    let M_y : ℕ → ℝ := fun y =>
      Real.exp ((R + 1) ^ 2 / 2 + U_max) * (U_max ^ y / (y.factorial : ℝ)) * (K_M * (1 + |((y : ℝ) - r ^ 2) / r|))
    have hM_sum : Summable M_y := by
      have h1 : Summable (fun y : ℕ => U_max ^ y / (y.factorial : ℝ)) := Real.summable_pow_div_factorial U_max
      have h2 : Summable (fun y : ℕ => (y : ℝ) * (U_max ^ y / (y.factorial : ℝ))) := by
        have := (poissonPmf_hasSum_mean hU_nn).summable.mul_left (Real.exp U_max)
        refine this.congr fun y => ?_; unfold poissonPmf
        have he : Real.exp U_max * Real.exp (-U_max) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hrew : Real.exp U_max * (Real.exp (-U_max) * U_max ^ y / (y.factorial : ℝ) * (y : ℝ)) =
            (Real.exp U_max * Real.exp (-U_max)) * ((y : ℝ) * (U_max ^ y / (y.factorial : ℝ))) := by ring
        rw [hrew, he, one_mul]
      refine Summable.of_nonneg_of_le (fun y => by dsimp [M_y]; positivity) (fun y => ?_)
        (((h1.mul_left (Real.exp ((R + 1) ^ 2 / 2 + U_max) * K_M * (1 + r))).add
          (h2.mul_left (Real.exp ((R + 1) ^ 2 / 2 + U_max) * K_M / r))))
      dsimp [M_y]
      have habs : |((y : ℝ) - r ^ 2) / r| ≤ (y : ℝ) / r + r := by
        rw [abs_div, abs_of_pos hr_pos]
        have h1' : |(y : ℝ) - r ^ 2| ≤ (y : ℝ) + r ^ 2 := by
          calc |(y : ℝ) - r ^ 2| ≤ |(y : ℝ)| + |r ^ 2| := abs_sub _ _
            _ = (y : ℝ) + r ^ 2 := by rw [abs_of_nonneg (Nat.cast_nonneg y), abs_of_nonneg (sq_nonneg r)]
        have h2' := div_le_div_of_nonneg_right h1' hr_pos.le
        have h3' : ((y : ℝ) + r ^ 2) / r = (y : ℝ) / r + r := by field_simp [hr_pos.ne']
        linarith
      have hmul : Real.exp ((R + 1) ^ 2 / 2 + U_max) * (U_max ^ y / (y.factorial : ℝ)) *
            (K_M * (1 + |((y : ℝ) - r ^ 2) / r|)) ≤
          Real.exp ((R + 1) ^ 2 / 2 + U_max) * (U_max ^ y / (y.factorial : ℝ)) *
            (K_M * (1 + r + (y : ℝ) / r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (by positivity)
      exact hmul.trans_eq (by ring)
    have hf_le : ∀ y : ℕ, ∀ w ∈ ball (0 : ℂ) (R + 1), ‖f_y y w‖ ≤ M_y y := by
      intro y w hw
      have hw_norm : ‖w‖ < R + 1 := by simpa using Metric.mem_ball.mp hw
      dsimp [f_y, M_y]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hlog_bd := (poissonM_log_linear_bound hb ha hba opt (((y : ℝ) - r ^ 2) / r)).2
      have hcp_le : ‖complexPoissonPmf (((r : ℂ) + w / 2) ^ 2) y‖ ≤
          Real.exp ((R + 1) ^ 2 / 2 + U_max) * (U_max ^ y / (y.factorial : ℝ)) := by
        unfold complexPoissonPmf
        rw [norm_div, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_natCast]
        have hu_norm : ‖((r : ℂ) + w / 2) ^ 2‖ ≤ U_max := by
          rw [norm_pow]
          have h1 : ‖(r : ℂ) + w / 2‖ ^ 2 = (r + w.re / 2) ^ 2 + (w.im / 2) ^ 2 := by
            rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
          rw [h1]
          have hwr : |w.re| ≤ R + 1 := (Complex.abs_re_le_norm w).trans hw_norm.le
          have hwi : |w.im| ≤ R + 1 := (Complex.abs_im_le_norm w).trans hw_norm.le
          have ha1 : (r + w.re / 2) ^ 2 ≤ (r + (R + 1) / 2) ^ 2 :=
            pow_le_pow_left₀ (by linarith [(abs_le.mp hwr).1]) (by linarith [(abs_le.mp hwr).2]) 2
          have ha2 : (w.im / 2) ^ 2 ≤ ((R + 1) / 2) ^ 2 := by
            rw [div_pow, div_pow, ← sq_abs w.im]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwi 2) (by norm_num)
          dsimp [U_max]; linarith
        have hre_ge : -((R + 1) ^ 2 / 2 + U_max) ≤ (((r : ℂ) + w / 2) ^ 2).re := by
          have h1 : (((r : ℂ) + w / 2) ^ 2).re = (r + w.re / 2) ^ 2 - (w.im / 2) ^ 2 := by
            simp [sq, Complex.mul_re, Complex.mul_im]
          rw [h1]
          have hwi : |w.im| ≤ R + 1 := (Complex.abs_im_le_norm w).trans hw_norm.le
          have ha2 : (w.im / 2) ^ 2 ≤ ((R + 1) / 2) ^ 2 := by
            rw [div_pow, div_pow, ← sq_abs w.im]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hwi 2) (by norm_num)
          nlinarith [sq_nonneg (r + w.re / 2), hU_nn]
        have hexp_le : Real.exp (-((((r : ℂ) + w / 2) ^ 2).re)) ≤ Real.exp ((R + 1) ^ 2 / 2 + U_max) :=
          Real.exp_le_exp.mpr (by linarith)
        rw [mul_div_assoc]
        exact mul_le_mul hexp_le
          (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hu_norm y) (Nat.cast_nonneg _))
          (by positivity) (Real.exp_pos _).le
      exact mul_le_mul hcp_le hlog_bd (abs_nonneg _) (by positivity)
    have hsum_diff : DifferentiableOn ℂ (fun w => ∑' y : ℕ, f_y y w) (ball (0 : ℂ) (R + 1)) := by
      refine differentiableOn_tsum_of_summable_norm hM_sum (fun y => ?_) isOpen_ball hf_le
      dsimp [f_y]; unfold complexPoissonPmf
      intro w _; exact (by fun_prop : DifferentiableAt ℂ _ w).differentiableWithinAt
    exact ((hu_diff.differentiableWithinAt).sub (hsum_diff z hz)).sub (differentiableWithinAt_const _)
  exact (hdiff.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball (by linarith))

/-! ## 4. Uniform Convergence of `poissonCenteredKKTC` & `C^m` Convergence of `poissonCenteredKKT` -/

set_option maxHeartbeats 600000 in
/-- Helper: uniform convergence `log (poissonM (opt n) v) → log (awgnM P v)` on `[-T, T]`. -/
lemma poissonM_log_tendsto_uniform_on_Icc {a₀ T η : ℝ} (ha₀ : 0 < a₀) (hT_pos : 0 < T) (hη : 0 < η)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P)) :
    ∀ᶠ n in atTop, ∀ v ∈ Icc (-T) T,
      |Real.log (poissonM (opt n) v) - Real.log (awgnM P v)| ≤ η := by
  obtain ⟨hM_bd, hM_pos, _, _⟩ := awgnM_props ha₀.le hP_supp
  set A_hi : ℝ := a₀ + 1
  have hAhi_pos : 0 < A_hi := by positivity
  set m_M : ℝ := Real.exp (-(A_hi * T + A_hi ^ 2 / 2))
  have hmM_pos : 0 < m_M := by positivity
  have hM_ge_mM : ∀ v ∈ Icc (-T) T, m_M ≤ awgnM P v := fun v hv => by
    refine le_trans (Real.exp_le_exp.mpr ?_) (hM_bd v).1
    have hvT : |v| ≤ T := abs_le.mpr hv
    dsimp [A_hi]; nlinarith [abs_nonneg v]
  set δ_log : ℝ := min (m_M / 2) (m_M * η / 2)
  have hδlog_pos : 0 < δ_log := by positivity
  set L_M : ℝ := A_hi * Real.exp (A_hi * (T + 1)) + 1
  have hLM_pos : 0 < L_M := by positivity
  set δ_v : ℝ := δ_log / (6 * L_M)
  have hδv_pos : 0 < δ_v := by positivity
  set K_v : ℕ := Nat.ceil (2 * T / δ_v) + 1
  let vPt : Fin K_v → ℝ := fun k => -T + ((k : ℕ) : ℝ) * δ_v
  let expBCF : Fin K_v → (ℝ →ᵇ ℝ) := fun k =>
    BoundedContinuousFunction.mkOfBound
      ⟨fun s => Real.exp (max (-A_hi) (min A_hi s) * vPt k - max (-A_hi) (min A_hi s) ^ 2 / 2),
        by fun_prop⟩
      (2 * Real.exp (A_hi * |vPt k|))
      (fun x y => by
        have hbd : ∀ s : ℝ, |Real.exp (max (-A_hi) (min A_hi s) * vPt k - max (-A_hi) (min A_hi s) ^ 2 / 2)| ≤
            Real.exp (A_hi * |vPt k|) := by
          intro s; rw [abs_of_pos (Real.exp_pos _)]
          apply Real.exp_le_exp.mpr
          set u := max (-A_hi) (min A_hi s)
          have hu : |u| ≤ A_hi := abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
          have h1 : u * vPt k ≤ |u| * |vPt k| := by rw [← abs_mul]; exact le_abs_self _
          nlinarith [sq_nonneg u, abs_nonneg (vPt k)]
        dsimp only [ContinuousMap.coe_mk]
        rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y]))
  have hvPt_ev : ∀ᶠ n in atTop, ∀ k : Fin K_v,
      |∫ s, expBCF k s ∂(centeredPrior (opt n) : Measure ℝ) - ∫ s, expBCF k s ∂(P : Measure ℝ)| ≤ δ_log / 4 := by
    rw [eventually_all]
    intro k
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) (expBCF k)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ht) (δ_log / 4) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Real.dist_eq _ _ ▸ hN n hn).le
  have hr_tend : Tendsto (fun n => b n + a n / 2) atTop atTop := hb_tend.atTop_add (ha_tend.div_const 2)
  have ha_ev : ∀ᶠ n in atTop, a n ≤ A_hi := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    dsimp [A_hi]; linarith [(abs_lt.mp (Real.dist_eq (a n) a₀ ▸ hN n hn)).2]
  set r_req : ℝ := max (4 * (A_hi + T + 4))
    (64 * (A_hi ^ 3 * (T + 2) + 1) * Real.exp (A_hi * (T + 2)) / δ_log + 1)
  filter_upwards [hvPt_ev, ha_ev, hr_tend.eventually (eventually_ge_atTop r_req)] with n hgrid ha_le hr_ge v hv
  set r := b n + a n / 2
  have hr_big : 4 * (A_hi + T + 4) ≤ r := (le_max_left _ _).trans hr_ge
  have hr_req2 : 64 * (A_hi ^ 3 * (T + 2) + 1) * Real.exp (A_hi * (T + 2)) / δ_log + 1 ≤ r :=
    (le_max_right _ _).trans hr_ge
  have hr_pos : 0 < r := by linarith
  have hLLR_diff : |poissonM (opt n) v - ∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(centeredPrior (opt n) : Measure ℝ)| ≤ δ_log / 4 := by
    have hint_sum : ∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(centeredPrior (opt n) : Measure ℝ) =
        ∑ i : Fin (opt n).k, (opt n).w.pmf i *
          Real.exp (intensityToCentered (b n) (a n) ((opt n).pts i) * v -
            intensityToCentered (b n) (a n) ((opt n).pts i) ^ 2 / 2) := by
      unfold centeredPrior
      have hind : ∀ s_set : Finset (Fin (opt n).k),
          ∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(∑ i ∈ s_set, ENNReal.ofReal ((opt n).w.pmf i) •
            Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) =
          ∑ i ∈ s_set, (opt n).w.pmf i *
            Real.exp (intensityToCentered (b n) (a n) ((opt n).pts i) * v -
              intensityToCentered (b n) (a n) ((opt n).pts i) ^ 2 / 2) := by
        intro s_set
        induction s_set using Finset.induction_on with
        | empty => simp
        | @insert i s_set hi ih =>
          rw [Finset.sum_insert hi, Finset.sum_insert hi]
          have hint_i : Integrable (fun s : ℝ => Real.exp (s * v - s ^ 2 / 2))
              (ENNReal.ofReal ((opt n).w.pmf i) • Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) :=
            Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne
          have hint_s : Integrable (fun s : ℝ => Real.exp (s * v - s ^ 2 / 2))
              (∑ j ∈ s_set, ENNReal.ofReal ((opt n).w.pmf j) • Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts j))) := by
            clear ih hi
            induction s_set using Finset.induction_on with
            | empty => simp [integrable_zero_measure]
            | @insert j t hj iht =>
              rw [Finset.sum_insert hj]
              exact Integrable.add_measure
                (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne) iht
          rw [integral_add_measure hint_i hint_s, ih, integral_smul_measure, integral_dirac,
            ENNReal.toReal_ofReal ((opt n).w.nonneg i), smul_eq_mul]
      exact hind Finset.univ
    rw [hint_sum]; unfold poissonM; rw [← Finset.sum_sub_distrib]
    calc |∑ i : Fin (opt n).k, ((opt n).w.pmf i * Real.exp (poissonStdLLR r (intensityToCentered (b n) (a n) ((opt n).pts i)) v) -
          (opt n).w.pmf i * Real.exp (intensityToCentered (b n) (a n) ((opt n).pts i) * v -
            intensityToCentered (b n) (a n) ((opt n).pts i) ^ 2 / 2))|
        ≤ ∑ i : Fin (opt n).k, (opt n).w.pmf i * (δ_log / 4) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ((opt n).w.nonneg i)]
          refine mul_le_mul_of_nonneg_left ?_ ((opt n).w.nonneg i)
          set t := intensityToCentered (b n) (a n) ((opt n).pts i)
          have ht_abs : |t| ≤ A_hi :=
            (abs_le.mpr (intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2)).trans ha_le
          have hδ : |t / (2 * r)| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_le_iff₀ (by positivity)]; linarith
          have hq := abs_log_one_add_sub_quad_le hδ
          have hdiff_llr : |poissonStdLLR r t v - (t * v - t ^ 2 / 2)| ≤ 2 * A_hi ^ 3 * (T + 2) / r := by
            have hrew : poissonStdLLR r t v - (t * v - t ^ 2 / 2) =
                2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2)) -
                t ^ 2 * v / (4 * r) := by unfold poissonStdLLR; field_simp [hr_pos.ne']; ring
            rw [hrew]
            have h1 : |2 * (r ^ 2 + r * v) * (Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2))| ≤
                A_hi ^ 3 / (2 * r) := by
              rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
              have habs : |r ^ 2 + r * v| ≤ 2 * r ^ 2 := by
                have := abs_add_le (r ^ 2) (r * v)
                rw [abs_of_nonneg (sq_nonneg r), abs_mul, abs_of_pos hr_pos] at this
                nlinarith [abs_le.mpr hv]
              have ht3 : |t / (2 * r)| ^ 3 ≤ A_hi ^ 3 / (8 * r ^ 3) := by
                rw [abs_div, abs_of_pos (by positivity : 0 < 2 * r), div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) ht_abs 3) (by positivity)
              calc 2 * |r ^ 2 + r * v| * |Real.log (1 + t / (2 * r)) - (t / (2 * r) - (t / (2 * r)) ^ 2 / 2)|
                  ≤ 2 * (2 * r ^ 2) * (A_hi ^ 3 / (8 * r ^ 3)) :=
                    mul_le_mul (mul_le_mul_of_nonneg_left habs (by norm_num)) (hq.trans ht3) (abs_nonneg _) (by positivity)
                _ = A_hi ^ 3 / (2 * r) := by field_simp [hr_pos.ne']; ring
            have h2 : |t ^ 2 * v / (4 * r)| ≤ A_hi ^ 2 * T / (4 * r) := by
              rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg t), abs_of_pos (by positivity : 0 < 4 * r)]
              have ht2 : t ^ 2 ≤ A_hi ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) ht_abs 2
              exact div_le_div_of_nonneg_right (mul_le_mul ht2 (abs_le.mpr hv) (abs_nonneg v) (sq_nonneg _)) (by positivity)
            have h3 : A_hi ^ 3 / (2 * r) + A_hi ^ 2 * T / (4 * r) ≤ 2 * A_hi ^ 3 * (T + 2) / r := by
              have hA1 : 1 ≤ A_hi := by dsimp [A_hi]; linarith
              have hcomb : A_hi ^ 3 / (2 * r) + A_hi ^ 2 * T / (4 * r) = (2 * A_hi ^ 3 + A_hi ^ 2 * T) / (4 * r) := by
                field_simp [hr_pos.ne']; ring
              rw [hcomb, div_le_div_iff₀ (by positivity) hr_pos]
              have hA23 : A_hi ^ 2 ≤ A_hi ^ 3 := by nlinarith [hA1, sq_nonneg A_hi]
              have hT23 : A_hi ^ 2 * T ≤ A_hi ^ 3 * T := mul_le_mul_of_nonneg_right hA23 hT_pos.le
              have hstep : 2 * A_hi ^ 3 + A_hi ^ 2 * T ≤ 8 * A_hi ^ 3 * (T + 2) := by
                have hA3 : 0 ≤ A_hi ^ 3 := pow_nonneg hAhi_pos.le 3
                have hA3T : 0 ≤ A_hi ^ 3 * T := mul_nonneg hA3 hT_pos.le
                linarith [hT23, hA3, hA3T]
              calc (2 * A_hi ^ 3 + A_hi ^ 2 * T) * r ≤ (8 * A_hi ^ 3 * (T + 2)) * r :=
                    mul_le_mul_of_nonneg_right hstep hr_pos.le
                _ = 2 * A_hi ^ 3 * (T + 2) * (4 * r) := by ring
            exact (abs_sub _ _).trans (by linarith)
          have hdiff_le1 : |poissonStdLLR r t v - (t * v - t ^ 2 / 2)| ≤ 1 :=
            hdiff_llr.trans (by
              rw [div_le_one hr_pos]
              have hexp1 : 1 ≤ Real.exp (A_hi * (T + 2)) := Real.one_le_exp (by positivity)
              have hδ1 : δ_log ≤ 1 := (min_le_left _ _).trans (by
                have : m_M ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hAhi_pos, hT_pos]); linarith)
              have h1' : 64 * (A_hi ^ 3 * (T + 2) + 1) ≤
                  64 * (A_hi ^ 3 * (T + 2) + 1) * Real.exp (A_hi * (T + 2)) / δ_log := by
                rw [le_div_iff₀ hδlog_pos]
                have hpos_f : 0 ≤ 64 * (A_hi ^ 3 * (T + 2) + 1) := by positivity
                have hstep1 : 64 * (A_hi ^ 3 * (T + 2) + 1) * δ_log ≤ 64 * (A_hi ^ 3 * (T + 2) + 1) := by nlinarith [hpos_f, hδ1]
                have hstep2 : 64 * (A_hi ^ 3 * (T + 2) + 1) ≤ 64 * (A_hi ^ 3 * (T + 2) + 1) * Real.exp (A_hi * (T + 2)) := by nlinarith [hpos_f, hexp1]
                exact hstep1.trans hstep2
              have h64 : 64 * (A_hi ^ 3 * (T + 2) + 1) ≤ r := by linarith [h1', hr_req2]
              have hnn : 0 ≤ A_hi ^ 3 * (T + 2) := by positivity
              linarith [h64, hnn])
          have hrew_exp : Real.exp (poissonStdLLR r t v) - Real.exp (t * v - t ^ 2 / 2) =
              Real.exp (t * v - t ^ 2 / 2) * (Real.exp (poissonStdLLR r t v - (t * v - t ^ 2 / 2)) - 1) := by
            rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
          rw [hrew_exp, abs_mul, abs_of_pos (Real.exp_pos _)]
          have he_bd : Real.exp (t * v - t ^ 2 / 2) ≤ Real.exp (A_hi * T) := by
            apply Real.exp_le_exp.mpr
            have h1 : t * v ≤ |t| * |v| := by rw [← abs_mul]; exact le_abs_self _
            have h2 : |t| * |v| ≤ A_hi * T := mul_le_mul ht_abs (abs_le.mpr hv) (abs_nonneg v) hAhi_pos.le
            nlinarith [sq_nonneg t]
          have hexp_1 : |Real.exp (poissonStdLLR r t v - (t * v - t ^ 2 / 2)) - 1| ≤
              2 * |poissonStdLLR r t v - (t * v - t ^ 2 / 2)| := by
            have hc := Complex.norm_exp_sub_one_le (x := ((poissonStdLLR r t v - (t * v - t ^ 2 / 2) : ℝ) : ℂ))
              (by rw [Complex.norm_real, Real.norm_eq_abs]; exact hdiff_le1)
            rwa [← Complex.ofReal_exp, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs, Complex.norm_real, Real.norm_eq_abs] at hc
          have h64 : 64 * (A_hi ^ 3 * (T + 2) + 1) * Real.exp (A_hi * (T + 2)) ≤ r * δ_log :=
            (div_le_iff₀ hδlog_pos).mp (by linarith)
          calc Real.exp (t * v - t ^ 2 / 2) * |Real.exp (poissonStdLLR r t v - (t * v - t ^ 2 / 2)) - 1|
              ≤ Real.exp (A_hi * T) * (2 * (2 * A_hi ^ 3 * (T + 2) / r)) :=
                mul_le_mul he_bd (hexp_1.trans (mul_le_mul_of_nonneg_left hdiff_llr (by norm_num)))
                  (abs_nonneg _) (Real.exp_pos _).le
            _ ≤ Real.exp (A_hi * (T + 2)) * (4 * (A_hi ^ 3 * (T + 2) + 1) / r) := by
                have h1 : Real.exp (A_hi * T) ≤ Real.exp (A_hi * (T + 2)) := Real.exp_le_exp.mpr (by nlinarith)
                have h2 : 2 * (2 * A_hi ^ 3 * (T + 2) / r) ≤ 4 * (A_hi ^ 3 * (T + 2) + 1) / r := by
                  have heq : 2 * (2 * A_hi ^ 3 * (T + 2) / r) = 4 * (A_hi ^ 3 * (T + 2)) / r := by ring
                  rw [heq]; exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
                exact mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
            _ ≤ δ_log / 4 := by
                rw [mul_div_assoc', div_le_iff₀ hr_pos]
                have hpos_e : 0 ≤ Real.exp (A_hi * (T + 2)) * (A_hi ^ 3 * (T + 2) + 1) := by positivity
                linarith [h64, hpos_e]
      _ = δ_log / 4 := by rw [← Finset.sum_mul, (opt n).w.sum_one, one_mul]
  set k_nat : ℕ := Nat.floor ((v + T) / δ_v)
  have hk_lt : k_nat < K_v := by
    have h1 : (v + T) / δ_v ≤ 2 * T / δ_v := div_le_div_of_nonneg_right (by linarith [hv.2]) hδv_pos.le
    have h2 : k_nat ≤ Nat.ceil (2 * T / δ_v) := Nat.floor_le_of_le (h1.trans (Nat.le_ceil _))
    dsimp [K_v]; omega
  let k₀ : Fin K_v := ⟨k_nat, hk_lt⟩
  have hdv : |v - vPt k₀| ≤ δ_v := by
    have hnn : 0 ≤ (v + T) / δ_v := div_nonneg (by linarith [hv.1]) hδv_pos.le
    have hfl1 := (le_div_iff₀ hδv_pos).mp (Nat.floor_le hnn)
    have hfl2 := (div_lt_iff₀ hδv_pos).mp (Nat.lt_floor_add_one ((v + T) / δ_v))
    dsimp [vPt, k₀]; rw [abs_le]; constructor <;> nlinarith
  have hlip_v : ∀ (Q : ProbabilityMeasure ℝ), (Q : Measure ℝ) (Icc (-A_hi) A_hi)ᶜ = 0 →
      |∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(Q : Measure ℝ) - ∫ s, expBCF k₀ s ∂(Q : Measure ℝ)| ≤ δ_log / 4 := by
    intro Q hQ_supp
    have haeQ : ∀ᵐ s ∂(Q : Measure ℝ), s ∈ Icc (-A_hi) A_hi := by rw [ae_iff]; convert hQ_supp using 2
    have heq_k0 : ∫ s, expBCF k₀ s ∂(Q : Measure ℝ) = ∫ s, Real.exp (s * vPt k₀ - s ^ 2 / 2) ∂(Q : Measure ℝ) := by
      refine integral_congr_ae ?_
      filter_upwards [haeQ] with s hs
      change Real.exp (max (-A_hi) (min A_hi s) * vPt k₀ - max (-A_hi) (min A_hi s) ^ 2 / 2) = _
      rw [min_eq_right hs.2, max_eq_right hs.1]
    rw [heq_k0]
    have hδv1 : δ_v ≤ 1 := by
      dsimp [δ_v]; rw [div_le_one (by positivity)]
      have : δ_log ≤ 1 := (min_le_left _ _).trans (by
        have : m_M ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hAhi_pos, hT_pos]); linarith)
      have : (1 : ℝ) ≤ L_M := by dsimp [L_M]; linarith [mul_nonneg hAhi_pos.le (Real.exp_pos (A_hi * (T + 1))).le]
      linarith
    have hvpt : |vPt k₀| ≤ T + 1 := by
      have := abs_sub_abs_le_abs_sub (vPt k₀) v
      rw [abs_sub_comm] at this; linarith [abs_le.mpr hv]
    have hint1 : Integrable (fun s : ℝ => Real.exp (s * v - s ^ 2 / 2)) (Q : Measure ℝ) :=
      (integrable_const (Real.exp (A_hi * T))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (by filter_upwards [haeQ] with s hs
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr
            have : s * v ≤ |s| * |v| := by rw [← abs_mul]; exact le_abs_self _
            have : |s| * |v| ≤ A_hi * T := mul_le_mul (abs_le.mpr hs) (abs_le.mpr hv) (abs_nonneg v) hAhi_pos.le
            nlinarith [sq_nonneg s])
    have hint2 : Integrable (fun s : ℝ => Real.exp (s * vPt k₀ - s ^ 2 / 2)) (Q : Measure ℝ) :=
      (integrable_const (Real.exp (A_hi * (T + 1)))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (by filter_upwards [haeQ] with s hs
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]; apply Real.exp_le_exp.mpr
            have : s * vPt k₀ ≤ |s| * |vPt k₀| := by rw [← abs_mul]; exact le_abs_self _
            have : |s| * |vPt k₀| ≤ A_hi * (T + 1) := mul_le_mul (abs_le.mpr hs) hvpt (abs_nonneg _) hAhi_pos.le
            nlinarith [sq_nonneg s])
    rw [← integral_sub hint1 hint2]
    calc |∫ s, (Real.exp (s * v - s ^ 2 / 2) - Real.exp (s * vPt k₀ - s ^ 2 / 2)) ∂(Q : Measure ℝ)|
        ≤ ∫ s, |Real.exp (s * v - s ^ 2 / 2) - Real.exp (s * vPt k₀ - s ^ 2 / 2)| ∂(Q : Measure ℝ) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _s, (L_M * δ_v) ∂(Q : Measure ℝ) := by
          refine integral_mono_ae (hint1.sub hint2).abs (integrable_const _) ?_
          filter_upwards [haeQ] with s hs
          have hmv : ∀ u ∈ Icc (min v (vPt k₀)) (max v (vPt k₀)),
              ‖s * Real.exp (s * u - s ^ 2 / 2)‖ ≤ L_M := by
            intro u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
            have hu_abs : |u| ≤ T + 1 := by
              rw [abs_le]; constructor
              · linarith [hu.1, le_min (by linarith [hv.1] : -(T + 1) ≤ v) (by linarith [(abs_le.mp hvpt).1] : -(T + 1) ≤ vPt k₀)]
              · linarith [hu.2, max_le (by linarith [hv.2] : v ≤ T + 1) (abs_le.mp hvpt).2]
            have h1 : s * u ≤ A_hi * (T + 1) := by
              have ha : s * u ≤ |s| * |u| := by rw [← abs_mul]; exact le_abs_self _
              exact ha.trans (mul_le_mul (abs_le.mpr hs) hu_abs (abs_nonneg u) hAhi_pos.le)
            have h2 : |s| * Real.exp (s * u - s ^ 2 / 2) ≤ A_hi * Real.exp (A_hi * (T + 1)) :=
              mul_le_mul (abs_le.mpr hs) (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg s])) (Real.exp_pos _).le hAhi_pos.le
            dsimp [L_M]; linarith
          have hderiv : ∀ u ∈ Icc (min v (vPt k₀)) (max v (vPt k₀)),
              HasDerivWithinAt (fun w : ℝ => Real.exp (s * w - s ^ 2 / 2))
                (s * Real.exp (s * u - s ^ 2 / 2)) (Icc (min v (vPt k₀)) (max v (vPt k₀))) u := fun u _ => by
            have h1 : HasDerivAt (fun w : ℝ => s * w - s ^ 2 / 2) s u := by
              simpa using ((hasDerivAt_id u).const_mul s).sub_const (s ^ 2 / 2)
            exact (h1.exp.congr_deriv (by ring)).hasDerivWithinAt
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hmv (convex_Icc _ _)
            ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
          rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left hdv hLM_pos.le)
      _ = L_M * δ_v := by simp
      _ ≤ δ_log / 4 := by dsimp [δ_v]; field_simp [hLM_pos.ne']; linarith
  have hPn_supp : (centeredPrior (opt n) : Measure ℝ) (Icc (-A_hi) A_hi)ᶜ = 0 := by
    unfold centeredPrior
    have hsum0 : ∀ s_set : Finset (Fin (opt n).k),
        (∑ i ∈ s_set, ENNReal.ofReal ((opt n).w.pmf i) •
          Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) (Icc (-A_hi) A_hi)ᶜ = 0 := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp
      | @insert i s_set hi ih =>
        rw [Finset.sum_insert hi, Measure.coe_add, Pi.add_apply, ih, add_zero,
          Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
        have hmem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
        rw [Set.indicator_of_notMem (by simp only [mem_compl_iff, mem_Icc, not_not]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩), mul_zero]
    exact hsum0 Finset.univ
  have hP_supp' : (P : Measure ℝ) (Icc (-A_hi) A_hi)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr fun s hs => ⟨by dsimp [A_hi]; linarith [hs.1], by dsimp [A_hi]; linarith [hs.2]⟩) hP_supp
  have h1 := hlip_v (centeredPrior (opt n)) hPn_supp
  have h2 := hlip_v P hP_supp'
  have h3 := hgrid k₀
  have hM_diff : |poissonM (opt n) v - awgnM P v| ≤ δ_log := by
    unfold awgnM
    have ht1 := abs_sub_le (poissonM (opt n) v) (∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(centeredPrior (opt n) : Measure ℝ)) (∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(P : Measure ℝ))
    have ht2 := abs_sub_le (∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(centeredPrior (opt n) : Measure ℝ)) (∫ s, expBCF k₀ s ∂(centeredPrior (opt n) : Measure ℝ)) (∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(P : Measure ℝ))
    have ht3 := abs_sub_le (∫ s, expBCF k₀ s ∂(centeredPrior (opt n) : Measure ℝ)) (∫ s, expBCF k₀ s ∂(P : Measure ℝ)) (∫ s, Real.exp (s * v - s ^ 2 / 2) ∂(P : Measure ℝ))
    rw [abs_sub_comm (∫ s, expBCF k₀ s ∂(P : Measure ℝ))] at ht3
    linarith
  have hb_ge : m_M ≤ awgnM P v := hM_ge_mM v hv
  have hδ1 : δ_log ≤ m_M / 2 := min_le_left _ _
  have hδ2 : δ_log ≤ m_M * η / 2 := min_le_right _ _
  have ha_pos' : 0 < poissonM (opt n) v := by linarith [(abs_le.mp hM_diff).1]
  set d := (poissonM (opt n) v - awgnM P v) / awgnM P v
  have hd : |d| ≤ 1 / 2 := by
    dsimp [d]; rw [abs_div, abs_of_pos (hM_pos v), div_le_iff₀ (hM_pos v)]; linarith
  have hlog_sub : Real.log (poissonM (opt n) v) - Real.log (awgnM P v) = Real.log (1 + d) := by
    rw [← Real.log_div ha_pos'.ne' (hM_pos v).ne']; congr 1; dsimp [d]; field_simp [(hM_pos v).ne']; ring
  rw [hlog_sub]
  have hlog_le : |Real.log (1 + d)| ≤ 2 * |d| := by
    have hq := abs_log_one_add_sub_quad_le hd
    have h3' : |d - d ^ 2 / 2| ≤ (3 / 2 : ℝ) * |d| := by
      have htri := abs_sub d (d ^ 2 / 2)
      have hsq : |d ^ 2 / 2| = |d| ^ 2 / 2 := by rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hsq] at htri; nlinarith [abs_nonneg d]
    have h4' : |d| ^ 3 ≤ (1 / 4 : ℝ) * |d| := by
      calc |d| ^ 3 = |d| ^ 2 * |d| := by ring
        _ ≤ (1 / 2) ^ 2 * |d| := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg d) hd 2) (abs_nonneg d)
        _ = (1 / 4 : ℝ) * |d| := by ring
    have h5' : |Real.log (1 + d)| ≤ |Real.log (1 + d) - (d - d ^ 2 / 2)| + |d - d ^ 2 / 2| := by
      calc |Real.log (1 + d)| = |(Real.log (1 + d) - (d - d ^ 2 / 2)) + (d - d ^ 2 / 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    linarith [abs_nonneg d]
  have hd_le : 2 * |d| ≤ η := by
    dsimp [d]; rw [abs_div, abs_of_pos (hM_pos v)]
    have h1' : |poissonM (opt n) v - awgnM P v| / awgnM P v ≤ δ_log / m_M :=
      div_le_div₀ hδlog_pos.le hM_diff hmM_pos hb_ge
    have h2' : 2 * (δ_log / m_M) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hmM_pos]; linarith [hδ2]
    linarith
  exact hlog_le.trans hd_le

/-- Generic Riemann sum approximation on `[-T, T]` for `y ∈ Finset.Icc (Nat.ceil (r^2 - T*r)) (Nat.floor (r^2 + T*r))`. -/
lemma riemann_sum_Icc_approx {T r B ω : ℝ} (hT : 1 ≤ T) (hr : 2 * T + 4 ≤ r)
    (hB : 0 ≤ B) (hω : 0 ≤ ω) {g : ℝ → ℂ} (hg_cont : Continuous g)
    (hg_bd : ∀ v ∈ Icc (-(T + 1)) (T + 1), ‖g v‖ ≤ B)
    (hg_osc : ∀ v₁ ∈ Icc (-(T + 1)) (T + 1), ∀ v₂ ∈ Icc (-(T + 1)) (T + 1),
      |v₁ - v₂| ≤ 1 / (2 * r) → ‖g v₁ - g v₂‖ ≤ ω) :
    let y_lo := Nat.ceil (r ^ 2 - T * r)
    let y_hi := Nat.floor (r ^ 2 + T * r)
    ‖(∑ y ∈ Finset.Icc y_lo y_hi, ((1 / r : ℝ) : ℂ) * g (((y : ℝ) - r ^ 2) / r)) -
      ∫ v in Icc (-T) T, g v‖ ≤ (2 * T + 2) * ω + 4 * B / r := by
  intro y_lo y_hi
  have hr_pos : 0 < r := by linarith
  have hcore_fin : ∀ y : ℕ, |((y : ℝ) - r ^ 2) / r| ≤ T ↔ y ∈ Finset.Icc y_lo y_hi := fun y => by
    rw [Finset.mem_Icc, abs_le, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
    · rintro ⟨h1, h2⟩
      have ha1 : r ^ 2 - T * r ≤ (y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
      have ha2 : (y : ℝ) ≤ r ^ 2 + T * r := (by exact_mod_cast h2 : (y : ℝ) ≤ (y_hi : ℝ)).trans (Nat.floor_le (by nlinarith))
      exact ⟨by linarith, by linarith⟩
  have hcard_Icc : ((Finset.Icc y_lo y_hi).card : ℝ) ≤ (2 * T + 2) * r := by
    rw [Nat.card_Icc]
    have h1 : (y_hi : ℝ) ≤ r ^ 2 + T * r := Nat.floor_le (by nlinarith)
    have h2 : r ^ 2 - T * r ≤ (y_lo : ℝ) := Nat.le_ceil _
    by_cases hle : y_lo ≤ y_hi + 1
    · rw [Nat.cast_sub hle]; push_cast; linarith [h1, h2, hr]
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; positivity
  let J : ℕ → Set ℝ := fun y => Ioc (((y : ℝ) - r ^ 2) / r - 1 / (2 * r)) (((y : ℝ) - r ^ 2) / r + 1 / (2 * r))
  have hJ_disj : Set.PairwiseDisjoint (Finset.Icc y_lo y_hi : Set ℕ) J := by
    intro y₁ _ y₂ _ hne
    rw [Function.onFun, Set.disjoint_left]
    intro v hv1 hv2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (y₁ : ℝ) + 1 ≤ (y₂ : ℝ) := by exact_mod_cast hlt
      have hdiff : ((y₁ : ℝ) - r ^ 2) / r + 1 / (2 * r) ≤ ((y₂ : ℝ) - r ^ 2) / r - 1 / (2 * r) := by
        rw [← sub_nonneg, show (((y₂ : ℝ) - r ^ 2) / r - 1 / (2 * r)) - (((y₁ : ℝ) - r ^ 2) / r + 1 / (2 * r)) =
          ((y₂ : ℝ) - (y₁ : ℝ) - 1) / r by field_simp [hr_pos.ne']; ring]
        exact div_nonneg (by linarith) hr_pos.le
      linarith [hv1.2, hv2.1]
    · have : (y₂ : ℝ) + 1 ≤ (y₁ : ℝ) := by exact_mod_cast hgt
      have hdiff : ((y₂ : ℝ) - r ^ 2) / r + 1 / (2 * r) ≤ ((y₁ : ℝ) - r ^ 2) / r - 1 / (2 * r) := by
        rw [← sub_nonneg, show (((y₁ : ℝ) - r ^ 2) / r - 1 / (2 * r)) - (((y₂ : ℝ) - r ^ 2) / r + 1 / (2 * r)) =
          ((y₁ : ℝ) - (y₂ : ℝ) - 1) / r by field_simp [hr_pos.ne']; ring]
        exact div_nonneg (by linarith) hr_pos.le
      linarith [hv2.2, hv1.1]
  set U_J : Set ℝ := ⋃ y ∈ Finset.Icc y_lo y_hi, J y
  have hUJ_eq : U_J = Ioc (((y_lo : ℝ) - r ^ 2) / r - 1 / (2 * r)) (((y_hi : ℝ) - r ^ 2) / r + 1 / (2 * r)) := by
    have hlo_le_hi : y_lo ≤ y_hi := by
      have h1 : (y_lo : ℝ) < r ^ 2 - T * r + 1 := Nat.ceil_lt_add_one (by nlinarith)
      have h2 : r ^ 2 + T * r - 1 < (y_hi : ℝ) := by linarith [Nat.lt_floor_add_one (r ^ 2 + T * r)]
      exact_mod_cast (show (y_lo : ℝ) ≤ (y_hi : ℝ) by nlinarith)
    ext v; simp only [U_J, mem_iUnion, Finset.mem_Icc, J, mem_Ioc]
    constructor
    · rintro ⟨y, ⟨h1, h2⟩, hv1, hv2⟩
      have h1' : (y_lo : ℝ) ≤ (y : ℝ) := by exact_mod_cast h1
      have h2' : (y : ℝ) ≤ (y_hi : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith [div_le_div_of_nonneg_right (show (y_lo : ℝ) - r ^ 2 ≤ (y : ℝ) - r ^ 2 by linarith) hr_pos.le],
        by linarith [div_le_div_of_nonneg_right (show (y : ℝ) - r ^ 2 ≤ (y_hi : ℝ) - r ^ 2 by linarith) hr_pos.le]⟩
    · rintro ⟨hv1, hv2⟩
      set y : ℕ := Nat.ceil (r ^ 2 + v * r - 1 / 2)
      have hnn : 0 ≤ r ^ 2 + v * r - 1 / 2 := by
        have hlo_ge : r ^ 2 - T * r ≤ (y_lo : ℝ) := Nat.le_ceil _
        have h2 := mul_lt_mul_of_pos_right hv1 hr_pos
        have h3 : (((y_lo : ℝ) - r ^ 2) / r - 1 / (2 * r)) * r = (y_lo : ℝ) - r ^ 2 - 1 / 2 := by field_simp [hr_pos.ne']
        have hnn_lo : 0 ≤ (y_lo : ℝ) - 1 := by
          have : 1 ≤ r ^ 2 - T * r := by nlinarith [hT, hr]
          linarith
        linarith
      have hy_ge : r ^ 2 + v * r - 1 / 2 ≤ (y : ℝ) := Nat.le_ceil _
      have hy_lt : (y : ℝ) < r ^ 2 + v * r + 1 / 2 := by linarith [Nat.ceil_lt_add_one hnn]
      have hy_lo_le : y_lo ≤ y := by
        have h1 := mul_lt_mul_of_pos_right hv1 hr_pos
        have h2 : (((y_lo : ℝ) - r ^ 2) / r - 1 / (2 * r)) * r = (y_lo : ℝ) - r ^ 2 - 1 / 2 := by field_simp [hr_pos.ne']
        have : y_lo < y + 1 := by exact_mod_cast (show (y_lo : ℝ) < ((y + 1 : ℕ) : ℝ) by push_cast; linarith)
        omega
      have hy_le_hi : y ≤ y_hi := by
        have h1 := mul_le_mul_of_nonneg_right hv2 hr_pos.le
        have h2 : (((y_hi : ℝ) - r ^ 2) / r + 1 / (2 * r)) * r = (y_hi : ℝ) - r ^ 2 + 1 / 2 := by field_simp [hr_pos.ne']
        have : y < y_hi + 1 := by exact_mod_cast (show (y : ℝ) < ((y_hi + 1 : ℕ) : ℝ) by push_cast; linarith)
        omega
      refine ⟨y, ⟨hy_lo_le, hy_le_hi⟩, ?_, ?_⟩
      · rw [sub_lt_iff_lt_add, div_lt_iff₀ hr_pos]
        have : (v + 1 / (2 * r)) * r = v * r + 1 / 2 := by field_simp [hr_pos.ne']
        linarith
      · rw [← sub_le_iff_le_add, le_div_iff₀ hr_pos]
        have : (v - 1 / (2 * r)) * r = v * r - 1 / 2 := by field_simp [hr_pos.ne']
        linarith
  have hsum_vs_UJ : ‖(∑ y ∈ Finset.Icc y_lo y_hi, ((1 / r : ℝ) : ℂ) * g (((y : ℝ) - r ^ 2) / r)) -
      ∫ v in U_J, g v‖ ≤ (2 * T + 2) * ω := by
    have hbi : ∫ v in U_J, g v = ∑ y ∈ Finset.Icc y_lo y_hi, ∫ v in J y, g v :=
      integral_biUnion_finset _ (fun _ _ => measurableSet_Ioc) hJ_disj
        (fun y _ => hg_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)
    rw [hbi, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hcell : ∀ y ∈ Finset.Icc y_lo y_hi,
        ‖((1 / r : ℝ) : ℂ) * g (((y : ℝ) - r ^ 2) / r) - ∫ v in J y, g v‖ ≤ (1 / r) * ω := by
      intro y hy
      have hvol : (volume (J y)).toReal = 1 / r := by
        dsimp [J]; rw [Real.volume_Ioc, ENNReal.toReal_ofReal (by
          have : 0 ≤ 1 / r := by positivity
          linarith [show (((y : ℝ) - r ^ 2) / r + 1 / (2 * r)) - (((y : ℝ) - r ^ 2) / r - 1 / (2 * r)) = 1 / r by ring])]
        field_simp [hr_pos.ne']; ring
      have hconst : ((1 / r : ℝ) : ℂ) * g (((y : ℝ) - r ^ 2) / r) = ∫ _v in J y, g (((y : ℝ) - r ^ 2) / r) := by
        rw [setIntegral_const, Measure.real_def, hvol, Complex.real_smul]
      rw [hconst, ← integral_sub (integrableOn_const (hs := by dsimp [J]; exact measure_Ioc_lt_top.ne))
        (hg_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)]
      calc ‖∫ v in J y, (g (((y : ℝ) - r ^ 2) / r) - g v)‖
          ≤ ∫ v in J y, ‖g (((y : ℝ) - r ^ 2) / r) - g v‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _v in J y, ω :=
            setIntegral_mono_on
              ((integrableOn_const (hs := by dsimp [J]; exact measure_Ioc_lt_top.ne)).sub
                (hg_cont.continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self)).norm
              (integrableOn_const (hs := by dsimp [J]; exact measure_Ioc_lt_top.ne))
              measurableSet_Ioc (fun v hv => by
                have hvy : |((y : ℝ) - r ^ 2) / r| ≤ T := (hcore_fin y).mpr hy
                have hdv : |((y : ℝ) - r ^ 2) / r - v| ≤ 1 / (2 * r) := by rw [abs_le]; constructor <;> linarith [hv.1, hv.2]
                have h1r : 1 / (2 * r) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
                exact hg_osc _ ⟨by linarith [(abs_le.mp hvy).1], by linarith [(abs_le.mp hvy).2]⟩
                  v ⟨by linarith [(abs_le.mp hvy).1, (abs_le.mp hdv).2], by linarith [(abs_le.mp hvy).2, (abs_le.mp hdv).1]⟩ hdv)
        _ = (1 / r) * ω := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, hvol]
    calc _ ≤ ∑ _y ∈ Finset.Icc y_lo y_hi, ((1 / r) * ω) := Finset.sum_le_sum hcell
      _ = ((Finset.Icc y_lo y_hi).card : ℝ) * ((1 / r) * ω) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 * T + 2) * r) * ((1 / r) * ω) := mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
      _ = (2 * T + 2) * ω := by field_simp [hr_pos.ne']
  have hUJ_vs_Icc : ‖(∫ v in U_J, g v) - ∫ v in Icc (-T) T, g v‖ ≤ 4 * B / r := by
    rw [setIntegral_congr_set Ioc_ae_eq_Icc.symm, hUJ_eq]
    set a₁ := ((y_lo : ℝ) - r ^ 2) / r - 1 / (2 * r)
    set b₁ := ((y_hi : ℝ) - r ^ 2) / r + 1 / (2 * r)
    have ha1_near : |a₁ - (-T)| ≤ 2 / r := by
      dsimp [a₁]
      have h1 : r ^ 2 - T * r ≤ (y_lo : ℝ) := Nat.le_ceil _
      have h2 : (y_lo : ℝ) < r ^ 2 - T * r + 1 := Nat.ceil_lt_add_one (by nlinarith)
      have h3 : ((y_lo : ℝ) - r ^ 2) / r + T = ((y_lo : ℝ) - (r ^ 2 - T * r)) / r := by field_simp [hr_pos.ne']; ring
      have h0 : 0 ≤ ((y_lo : ℝ) - r ^ 2) / r + T := by rw [h3]; exact div_nonneg (by linarith) hr_pos.le
      have h1r : ((y_lo : ℝ) - r ^ 2) / r + T ≤ 1 / r := by rw [h3]; exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
      have hpos : 0 ≤ 1 / r := by positivity
      have heq1 : 1 / (2 * r) = (1 / r) / 2 := by ring
      have heq2 : 2 / r = 2 * (1 / r) := by ring
      rw [abs_le]; constructor <;> linarith
    have hb1_near : |b₁ - T| ≤ 2 / r := by
      dsimp [b₁]
      have h1 : (y_hi : ℝ) ≤ r ^ 2 + T * r := Nat.floor_le (by nlinarith)
      have h2 : r ^ 2 + T * r - 1 < (y_hi : ℝ) := by linarith [Nat.lt_floor_add_one (r ^ 2 + T * r)]
      have h3 : ((y_hi : ℝ) - r ^ 2) / r - T = ((y_hi : ℝ) - (r ^ 2 + T * r)) / r := by field_simp [hr_pos.ne']; ring
      have h0 : -(1 / r) ≤ ((y_hi : ℝ) - r ^ 2) / r - T := by
        rw [h3, show -(1 / r) = (-1) / r by ring]; exact div_le_div_of_nonneg_right (by linarith) hr_pos.le
      have hle0 : ((y_hi : ℝ) - r ^ 2) / r - T ≤ 0 := by rw [h3]; exact div_nonpos_of_nonpos_of_nonneg (by linarith) hr_pos.le
      have hpos : 0 ≤ 1 / r := by positivity
      have heq1 : 1 / (2 * r) = (1 / r) / 2 := by ring
      have heq2 : 2 / r = 2 * (1 / r) := by ring
      rw [abs_le]; constructor <;> linarith
    have h2r_le1 : 2 / r ≤ 1 := by rw [div_le_one hr_pos]; linarith
    have ha1_lt_b1 : a₁ ≤ b₁ := by linarith [(abs_le.mp ha1_near).2, (abs_le.mp hb1_near).1]
    rw [← intervalIntegral.integral_of_le ha1_lt_b1, ← intervalIntegral.integral_of_le (by linarith)]
    have hsub : (∫ v in a₁..b₁, g v) - (∫ v in (-T)..T, g v) = (∫ v in a₁..(-T), g v) + (∫ v in T..b₁, g v) := by
      have hint_all : ∀ c d : ℝ, IntervalIntegrable g volume c d := fun c d => hg_cont.intervalIntegrable c d
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hint_all a₁ (-T)) (hint_all (-T) T)
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hint_all a₁ T) (hint_all T b₁)
      rw [← h2, ← h1]; ring
    rw [hsub]
    have hbd_sub : ∀ c d : ℝ, c ∈ Icc (-(T + 1)) (T + 1) → d ∈ Icc (-(T + 1)) (T + 1) → |c - d| ≤ 2 / r →
        ‖∫ v in c..d, g v‖ ≤ B * (2 / r) := by
      intro c d hc hd hcd
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := B) (fun v hv => by
        apply hg_bd v
        have hv_mem := Set.uIoc_subset_uIcc hv
        exact ⟨le_trans (le_min hc.1 hd.1) (by rcases le_total c d with h | h <;> [rw [uIcc_of_le h] at hv_mem; rw [uIcc_of_ge h] at hv_mem] <;> simp [min_le_iff, hv_mem.1]),
          le_trans (by rcases le_total c d with h | h <;> [rw [uIcc_of_le h] at hv_mem; rw [uIcc_of_ge h] at hv_mem] <;> simp [le_max_iff, hv_mem.2]) (max_le hc.2 hd.2)⟩)
      rw [abs_sub_comm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hcd hB)
    have hA := hbd_sub a₁ (-T) ⟨by linarith [(abs_le.mp ha1_near).1], by linarith [(abs_le.mp ha1_near).2]⟩ ⟨by linarith, by linarith⟩ ha1_near
    have hB' := hbd_sub T b₁ ⟨by linarith, by linarith⟩ ⟨by linarith [(abs_le.mp hb1_near).1], by linarith [(abs_le.mp hb1_near).2]⟩ (by rwa [abs_sub_comm])
    exact (norm_add_le _ _).trans (by linarith [show B * (2 / r) + B * (2 / r) = 4 * B / r by ring])
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hsum_vs_UJ hUJ_vs_Icc)

/-- The non-capacity analytic centered Poisson divergence `D_n(z)`. -/
private noncomputable def poissonCenteredDivC {b a : ℝ}
    (opt : ShamaiOptimizer (b ^ 2) (2 * a * b + a ^ 2)) (z : ℂ) : ℂ :=
  let r := b + a / 2
  let u : ℂ := ((r : ℂ) + z / 2) ^ 2
  u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) -
    ∑' y : ℕ, complexPoissonPmf u y * (Real.log (poissonM opt (((y : ℝ) - r ^ 2) / r)) : ℂ)

set_option maxHeartbeats 2400000 in
/-- Uniform convergence of the analytic centered Poisson divergence `poissonCenteredDivC (opt n) z`
to `awgnDivC P z` on `closedBall (0 : ℂ) R`. -/
private theorem poissonCenteredDivC_tendsto_uniform {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : a₀ < R)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P)) :
    TendstoUniformlyOn (fun n z => poissonCenteredDivC (opt n) z)
      (awgnDivC P) atTop (closedBall (0 : ℂ) R) := by
  let D_n : ℕ → ℂ → ℂ := fun n z => poissonCenteredDivC (opt n) z
  have hD_unif : TendstoUniformlyOn D_n (awgnDivC P) atTop (closedBall (0 : ℂ) R) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨hM_bd, hM_pos, hM_cont, hM_log⟩ := awgnM_props ha₀.le hP_supp
    set A_hi : ℝ := a₀ + 1
    have hAhi_pos : 0 < A_hi := by positivity
    set K_M : ℝ := 2 * A_hi + 2 * A_hi ^ 2 + 1
    have hKM_pos : 0 < K_M := by positivity
    -- Step 1: Choose `T ≥ 1` large enough so BOTH the complex Poisson tail and Gaussian tail are `≤ ε / 8`!
    have hint_gtail : Integrable (fun v : ℝ => Real.exp (R ^ 2) * (A_hi * |v| + A_hi ^ 2 / 2) * Real.exp (-(v ^ 2) / 4)) volume := by
      have hbase := integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 8 by norm_num)
      refine (hbase.const_mul (Real.exp (R ^ 2) * (A_hi + A_hi ^ 2 / 2 + 1) * 200)).mono'
        (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : A_hi * |v| + A_hi ^ 2 / 2 ≤ (A_hi + A_hi ^ 2 / 2 + 1) * (1 + v ^ 2) := by
        have : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
        nlinarith [sq_nonneg v]
      have h2 : (1 + v ^ 2) * Real.exp (-(v ^ 2) / 8) ≤ 200 := by
        have ha : v ^ 2 / 8 ≤ Real.exp (v ^ 2 / 8) := by linarith [Real.add_one_le_exp (v ^ 2 / 8)]
        have hb := mul_le_mul_of_nonneg_left ha (Real.exp_pos (-(v ^ 2) / 8)).le
        rw [← Real.exp_add, show -(v ^ 2) / 8 + v ^ 2 / 8 = 0 by ring, Real.exp_zero] at hb
        have hc : Real.exp (-(v ^ 2) / 8) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg v])
        linarith
      have hsplit : Real.exp (-(v ^ 2) / 4) = Real.exp (-(v ^ 2) / 8) * Real.exp (-(1 / 8 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hstep : Real.exp (R ^ 2) * (A_hi * |v| + A_hi ^ 2 / 2) * Real.exp (-(v ^ 2) / 8) ≤
          Real.exp (R ^ 2) * (A_hi + A_hi ^ 2 / 2 + 1) * 200 := by
        have ha := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-(v ^ 2) / 8)).le
        have hb := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.exp (R ^ 2) * (A_hi + A_hi ^ 2 / 2 + 1) by positivity)
        have hc := mul_le_mul_of_nonneg_left ha (Real.exp_pos (R ^ 2)).le
        linarith
      have hd := mul_le_mul_of_nonneg_right hstep (Real.exp_pos (-(1 / 8 : ℝ) * v ^ 2)).le
      linarith
    have hgtail_tend : Tendsto (fun T : ℝ => ∫ v in (Icc (-T) T)ᶜ,
        Real.exp (R ^ 2) * (A_hi * |v| + A_hi ^ 2 / 2) * Real.exp (-(v ^ 2) / 4)) atTop (nhds 0) := by
      have hdct : Tendsto (fun T : ℝ => ∫ v : ℝ, (Icc (-T) T)ᶜ.indicator
          (fun s => Real.exp (R ^ 2) * (A_hi * |s| + A_hi ^ 2 / 2) * Real.exp (-(s ^ 2) / 4)) v)
          atTop (nhds (∫ _v : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_filter_of_dominated_convergence _
          (Eventually.of_forall fun T => hint_gtail.aestronglyMeasurable.indicator measurableSet_Icc.compl)
          (Eventually.of_forall fun T => Eventually.of_forall fun v => by
            by_cases hv : v ∈ (Icc (-T) T)ᶜ
            · rw [Set.indicator_of_mem hv, Real.norm_of_nonneg (by positivity)]
            · rw [Set.indicator_of_notMem hv, norm_zero]; positivity)
          hint_gtail
          (Eventually.of_forall fun v => by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [eventually_ge_atTop |v|] with T hT
            rw [Set.indicator_of_notMem (by simp [abs_le.mp hT])])
      rw [integral_zero] at hdct
      exact hdct.congr fun T => integral_indicator measurableSet_Icc.compl
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hgtail_tend) (ε / 8) (by positivity)
    set C_ptail : ℝ := Real.exp (R ^ 2 / 2) * K_M * 16 * (8 * ((R + 2) ^ 4 + 1) + 256)
    have hCpt_pos : 0 < C_ptail := by positivity
    set T : ℝ := max (max (2 * R + 4) T₁) (Real.sqrt (8 * C_ptail / ε) + 1)
    have hT_ge : 2 * R + 4 ≤ T := (le_max_left _ _).trans (le_max_left _ _)
    have hT_pos : 0 < T := by linarith
    have hT_ge1 : 1 ≤ T := by linarith
    have hgtail_le : ∫ v in (Icc (-T) T)ᶜ,
        Real.exp (R ^ 2) * (A_hi * |v| + A_hi ^ 2 / 2) * Real.exp (-(v ^ 2) / 4) ≤ ε / 8 := by
      have h1 := hT₁ T ((le_max_right _ _).trans (le_max_left _ _))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc.compl fun _ _ => by positivity)] at h1
      exact h1.le
    have hptail_le : C_ptail / T ^ 2 ≤ ε / 8 := by
      have h1 : Real.sqrt (8 * C_ptail / ε) ≤ T := by linarith [le_max_right (max (2 * R + 4) T₁) (Real.sqrt (8 * C_ptail / ε) + 1)]
      have hsq : 8 * C_ptail / ε ≤ T ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        rwa [Real.sq_sqrt (by positivity)] at this
      rw [div_le_iff₀ (by positivity)]
      linarith [(div_le_iff₀ hε).mp hsq]
    -- Step 2: Uniform convergence `log (poissonM (opt n) v) → log (awgnM P v)` on `[-T, T]`!
    set M_gauss_T : ℝ := (2 * T + 2) * Real.exp (R ^ 2)
    have hMgT_pos : 0 < M_gauss_T := by positivity
    have hM_close_ev : ∀ᶠ n in atTop, ∀ v ∈ Icc (-T) T,
        |Real.log (poissonM (opt n) v) - Real.log (awgnM P v)| ≤ ε / (64 * M_gauss_T) :=
      poissonM_log_tendsto_uniform_on_Icc ha₀ hT_pos (by positivity) hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend
    -- Complex local limit on `closedBall 0 R × [-T, T]`:
    set M_logT : ℝ := K_M * (1 + T) + 1
    have hMlogT_pos : 0 < M_logT := by positivity
    obtain ⟨r_loc, hrloc_ge, hloc⟩ := complex_poisson_local_limit (by linarith : 0 < R) hT_pos
      (show (0 : ℝ) < ε / (16 * (2 * T + 2) * M_logT) by positivity)
    -- Riemann sum approximation of `∫_{-T}^T (2π)^{-1/2} exp(-(v - z)^2 / 2) * log(awgnM P v) dv` uniformly in `z ∈ closedBall 0 R`:
    have huc_logM := isCompact_Icc (a := -(T + 1)) (b := T + 1) |>.uniformContinuousOn_of_continuous
      (hM_cont.log fun v => (hM_pos v).ne').continuousOn
    rw [Metric.uniformContinuousOn_iff] at huc_logM
    set η_riem : ℝ := ε / (32 * (2 * T + 2) * Real.exp (R ^ 2))
    obtain ⟨δ_riem, hδr_pos, hδr⟩ := huc_logM η_riem (by positivity)
    -- Combine all `atTop` thresholds into one `filter_upwards`:
    have hr_tend : Tendsto (fun n => b n + a n / 2) atTop atTop :=
      hb_tend.atTop_add (ha_tend.div_const 2)
    have ha_ev : ∀ᶠ n in atTop, a n ≤ A_hi := by
      have := (Metric.tendsto_atTop.mp ha_tend) 1 zero_lt_one
      obtain ⟨N, hN⟩ := this
      filter_upwards [eventually_ge_atTop N] with n hn
      have h1 := Real.dist_eq (a n) a₀ ▸ hN n hn
      dsimp [A_hi]; linarith [(abs_lt.mp h1).2]
    set r_req : ℝ := max (max r_loc (4 * (R + A_hi + T + 4)))
      (max (1 / δ_riem + 4) (max (32 * (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) / ε + 1)
        (max (64 * (R ^ 3 + 1) / ε + 1) 1)))
    filter_upwards [hM_close_ev, ha_ev, hr_tend.eventually (eventually_ge_atTop r_req)] with n hM_close ha_le hr_ge
    intro z hz
    set r := b n + a n / 2
    have hr_loc : r_loc ≤ r := ((le_max_left _ _).trans (le_max_left _ _)).trans hr_ge
    have hr_big : 4 * (R + A_hi + T + 4) ≤ r := ((le_max_right _ _).trans (le_max_left _ _)).trans hr_ge
    have hr_pos : 0 < r := by linarith
    have hz_norm : ‖z‖ ≤ R := by simpa using mem_closedBall_iff_norm.mp hz
    have hba : 2 * a n ≤ r := by linarith
    -- First: `‖u * log(u / r^2) - u + r^2 - z^2 / 2‖ ≤ ε / 8`:
    set u : ℂ := ((r : ℂ) + z / 2) ^ 2
    have hpart_u : ‖u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2‖ ≤ ε / 8 := by
      set w : ℂ := z / (2 * (r : ℂ))
      have hw : ‖w‖ ≤ 1 / 2 := by
        dsimp [w]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_le_iff₀ (by positivity)]; linarith
      have hlog_sq : Complex.log (u / (r ^ 2 : ℂ)) = 2 * Complex.log (1 + w) := by
        have h1 : u / (r ^ 2 : ℂ) = (1 + w) ^ 2 := by
          dsimp [u, w]; have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          field_simp [hrC]
        rw [h1]
        have hre : 0 < (1 + w).re := by
          have h2 : |w.re| ≤ 1 / 2 := (Complex.abs_re_le_norm w).trans hw
          simp only [Complex.add_re, Complex.one_re]; linarith [(abs_le.mp h2).1]
        have hne : 1 + w ≠ 0 := fun h0 => by rw [h0, Complex.zero_re] at hre; linarith
        have harg : (1 + w).arg ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
          have hcos_pos : 0 < Real.cos (1 + w).arg := by
            have hcos := Complex.cos_arg hne
            rw [hcos]; exact div_pos hre (norm_pos_iff.mpr hne)
          have hmem := Complex.arg_mem_Ioc (1 + w)
          constructor
          · by_contra hle; push_neg at hle
            have hcos_le : Real.cos (1 + w).arg ≤ 0 := by
              rw [← Real.cos_neg]
              exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [hmem.1])
            linarith
          · by_contra hle; push_neg at hle
            have hcos_le : Real.cos (1 + w).arg ≤ 0 :=
              Real.cos_nonpos_of_pi_div_two_le_of_le hle (by linarith [hmem.2, Real.pi_pos])
            linarith
        have hsum_arg : (1 + w).arg + (1 + w).arg ∈ Ioc (-Real.pi) Real.pi :=
          ⟨by linarith [harg.1], by linarith [harg.2]⟩
        rw [sq, Complex.log_mul hne hne hsum_arg]; ring
      rw [hlog_sq]
      have hrew : u * (2 * Complex.log (1 + w)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2 =
          2 * u * (Complex.log (1 + w) - (w - w ^ 2 / 2)) - z ^ 4 / (16 * (r : ℂ) ^ 2) := by
        have hpoly : 2 * u * (w - w ^ 2 / 2) - u + (r ^ 2 : ℂ) - z ^ 2 / 2 =
            -(z ^ 4 / (16 * (r : ℂ) ^ 2)) := by
          dsimp [u, w]
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          field_simp [hrC]; ring
        linear_combination hpoly
      rw [hrew]
      have hq := complex_log_one_add_sub_quad_le hw
      have hu_norm : ‖u‖ ≤ 2 * r ^ 2 := by
        dsimp [u]; rw [norm_pow]
        have h1 : ‖(r : ℂ) + z / 2‖ ≤ (5 / 4 : ℝ) * r := by
          calc ‖(r : ℂ) + z / 2‖ ≤ ‖(r : ℂ)‖ + ‖z / 2‖ := norm_add_le _ _
            _ = r + ‖z‖ / 2 := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le, norm_div, Complex.norm_ofNat]
            _ ≤ (5 / 4 : ℝ) * r := by linarith
        calc ‖(r : ℂ) + z / 2‖ ^ 2 ≤ ((5 / 4 : ℝ) * r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ ≤ 2 * r ^ 2 := by nlinarith [sq_nonneg r]
      have hw3 : ‖w‖ ^ 3 ≤ R ^ 3 / (8 * r ^ 3) := by
        dsimp [w]; rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          div_pow, mul_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
        exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_norm 3) (by positivity)
      have h1 : ‖2 * u * (Complex.log (1 + w) - (w - w ^ 2 / 2))‖ ≤ R ^ 3 / r := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat]
        calc 2 * ‖u‖ * ‖Complex.log (1 + w) - (w - w ^ 2 / 2)‖
            ≤ 2 * (2 * r ^ 2) * (2 * (R ^ 3 / (8 * r ^ 3))) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hu_norm (by norm_num))
                (hq.trans (mul_le_mul_of_nonneg_left hw3 (by norm_num))) (norm_nonneg _) (by positivity)
          _ = R ^ 3 / r := by field_simp [hr_pos.ne']; ring
      have h3 : ‖z ^ 4 / (16 * (r : ℂ) ^ 2)‖ ≤ R ^ 3 / (4 * r) := by
        rw [norm_div, norm_pow, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        calc ‖z‖ ^ 4 / (16 * r ^ 2) ≤ R ^ 4 / (16 * r ^ 2) :=
              div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg z) hz_norm 4) (by positivity)
          _ ≤ R ^ 3 / (4 * r) := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              have hRpos : 0 ≤ R := (ha₀.trans hR).le
              have hRr : R ≤ r := by linarith
              have hpos : 0 ≤ R ^ 3 * r := mul_nonneg (pow_nonneg hRpos 3) hr_pos.le
              nlinarith [hRr, hpos]
      have h4 : 2 * R ^ 3 / r ≤ ε / 8 := by
        have hreq' : 64 * (R ^ 3 + 1) / ε + 1 ≤ r :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))).trans hr_ge
        have h5 : 64 * (R ^ 3 + 1) ≤ r * ε := (div_le_iff₀ hε).mp (by linarith)
        rw [div_le_iff₀ hr_pos]
        have hRpos : 0 ≤ R := (ha₀.trans hR).le
        have h1' : 2 * R ^ 3 ≤ 8 * (R ^ 3 + 1) := by nlinarith [pow_nonneg hRpos 3]
        have h2' : r * ε = 8 * (ε / 8 * r) := by ring
        linarith [h5, h1', h2']
      have htri := norm_sub_le (2 * u * (Complex.log (1 + w) - (w - w ^ 2 / 2))) (z ^ 4 / (16 * (r : ℂ) ^ 2))
      have hsum : R ^ 3 / r + R ^ 3 / (4 * r) ≤ 2 * R ^ 3 / r := by
        have hRpos : 0 ≤ R := (ha₀.trans hR).le
        have : 0 ≤ R ^ 3 / r := div_nonneg (pow_nonneg hRpos 3) hr_pos.le
        have heq : R ^ 3 / r + R ^ 3 / (4 * r) = (5 / 4 : ℝ) * (R ^ 3 / r) := by ring
        have heq2 : 2 * R ^ 3 / r = 2 * (R ^ 3 / r) := by ring
        linarith
      linarith
    -- Third: compare `∑' y, complexPoissonPmf u y * log(poissonM (opt n) v_y)` with `∫ v, (2π)^{-1/2} exp(-(v - z)^2/2) * log(awgnM P v) dv`:
    -- Split `y` at `|v_y| ≤ T` and `|v_y| > T`, and split the integral at `[-T, T]` and `[-T, T]ᶜ`!
    -- Tail of complex Poisson sum (`|v_y| > T`):
    have hnorm_cp : ∀ y : ℕ, ‖complexPoissonPmf u y‖ = Real.exp (z.im ^ 2 / 2) * poissonPmf ‖u‖ y := by
      intro y; unfold complexPoissonPmf poissonPmf
      rw [norm_div, norm_mul, Complex.norm_exp, norm_pow, Complex.norm_natCast]
      have hdiff_u : ‖u‖ - u.re = z.im ^ 2 / 2 := by
        dsimp [u]
        have h1 : ‖((r : ℂ) + z / 2) ^ 2‖ = (r + z.re / 2) ^ 2 + (z.im / 2) ^ 2 := by
          rw [norm_pow, Complex.sq_norm, Complex.normSq_apply]; simp; ring
        have h2 : (((r : ℂ) + z / 2) ^ 2).re = (r + z.re / 2) ^ 2 - (z.im / 2) ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [h1, h2]; ring
      have hexp_eq : Real.exp (z.im ^ 2 / 2) * Real.exp (-‖u‖) = Real.exp (-u.re) := by
        rw [← Real.exp_add]; congr 1; linarith [hdiff_u]
      rw [show Real.exp (z.im ^ 2 / 2) * (Real.exp (-‖u‖) * ‖u‖ ^ y / (y.factorial : ℝ)) =
        (Real.exp (z.im ^ 2 / 2) * Real.exp (-‖u‖)) * ‖u‖ ^ y / (y.factorial : ℝ) by ring, hexp_eq]
      simp [Complex.neg_re]
    have hu_norm_ge : r ^ 2 / 2 ≤ ‖u‖ := by
      dsimp [u]; rw [norm_pow]
      have h1 : ‖(r : ℂ) + z / 2‖ ≥ (3 / 4 : ℝ) * r := by
        have hzr : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_norm
        have h2 : ((r : ℂ) + z / 2).re ≤ ‖(r : ℂ) + z / 2‖ := Complex.re_le_norm _
        simp only [Complex.add_re, Complex.ofReal_re, Complex.div_ofNat_re] at h2
        linarith [(abs_le.mp hzr).1]
      have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (3 / 4) * r) h1 2
      nlinarith [sq_nonneg r]
    have hu_norm_diff : |‖u‖ - r ^ 2| ≤ (5 / 4 : ℝ) * R * r := by
      dsimp [u]; rw [norm_pow]
      have h1 : ‖(r : ℂ) + z / 2‖ ^ 2 = (r + z.re / 2) ^ 2 + (z.im / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      rw [h1]
      have hzr : |z.re| ≤ R := (Complex.abs_re_le_norm z).trans hz_norm
      have hsq : z.re ^ 2 + z.im ^ 2 ≤ R ^ 2 := by
        have hnsq := Complex.sq_norm z
        rw [Complex.normSq_apply] at hnsq
        nlinarith [pow_le_pow_left₀ (norm_nonneg z) hz_norm 2]
      have hR2r : R ^ 2 / 4 ≤ (1 / 4 : ℝ) * R * r := by
        have hRpos : 0 ≤ R := (ha₀.trans hR).le
        have hRr : R ≤ r := by linarith
        nlinarith [hRpos, hRr]
      rw [abs_le]; constructor <;> nlinarith [(abs_le.mp hzr).1, (abs_le.mp hzr).2, hsq, hR2r, sq_nonneg z.re, sq_nonneg z.im]
    -- Apply `poisson_fourth_moment_tail` at `B := r^2, x := (r^2 - ‖u‖) / r`!
    set x_u : ℝ := (r ^ 2 - ‖u‖) / r
    have hxu_abs : |x_u| ≤ (5 / 4 : ℝ) * R := by
      dsimp [x_u]; rw [abs_div, abs_of_pos hr_pos, div_le_iff₀ hr_pos, abs_sub_comm]; exact hu_norm_diff
    have hu_eq_B : r ^ 2 - x_u * Real.sqrt (r ^ 2) = ‖u‖ := by
      rw [Real.sqrt_sq hr_pos.le]; dsimp [x_u]; field_simp [hr_pos.ne']; ring
    obtain ⟨hsum_u2, htail_u⟩ := poisson_fourth_moment_tail (x := x_u) (T := T) (B := r ^ 2) hT_ge1 (by
      rw [max_le_iff]; constructor
      · nlinarith [hr_big]
      · have : x_u ^ 2 ≤ ((5 / 4 : ℝ) * R) ^ 2 := by rw [← sq_abs x_u]; exact pow_le_pow_left₀ (abs_nonneg _) hxu_abs 2
        have hRpos : 0 ≤ R := (ha₀.trans hR).le
        nlinarith [hr_big, sq_nonneg R, hRpos])
    rw [hu_eq_B, Real.sqrt_sq hr_pos.le] at hsum_u2 htail_u
    have hterm_bound : ∀ y : ℕ,
        ‖complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ)‖ ≤
        2 * Real.exp (R ^ 2 / 2) * K_M * (poissonPmf ‖u‖ y * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2)) := by
      intro y
      rw [norm_mul, hnorm_cp y, Complex.norm_real, Real.norm_eq_abs]
      have h1 : Real.exp (z.im ^ 2 / 2) ≤ Real.exp (R ^ 2 / 2) := by
        apply Real.exp_le_exp.mpr
        have : z.im ^ 2 ≤ R ^ 2 := by rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz_norm) 2
        linarith
      have h2 := (poissonM_log_linear_bound (hb_pos n) (ha_pos n) hba (opt n) (((y : ℝ) - r ^ 2) / r)).2
      have hKM_le : 2 * a n + 2 * (a n) ^ 2 + 1 ≤ K_M := by
        dsimp [K_M]; have : (a n) ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ (ha_pos n).le ha_le 2; linarith
      have h3 : 1 + |((y : ℝ) - r ^ 2) / r| ≤ 2 * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2) := by
        have hsq : |((y : ℝ) - r ^ 2) / r| ^ 2 = ((r ^ 2 - (y : ℝ)) / r) ^ 2 := by rw [sq_abs]; ring
        nlinarith [sq_nonneg (|((y : ℝ) - r ^ 2) / r| - 1)]
      have h2' : |Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r))| ≤
          2 * K_M * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2) := by
        calc |Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r))|
            ≤ K_M * (1 + |((y : ℝ) - r ^ 2) / r|) := h2.trans (mul_le_mul_of_nonneg_right hKM_le (by positivity))
          _ ≤ K_M * (2 * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2)) := mul_le_mul_of_nonneg_left h3 hKM_pos.le
          _ = 2 * K_M * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2) := by ring
      calc (Real.exp (z.im ^ 2 / 2) * poissonPmf ‖u‖ y) * |Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r))|
          ≤ (Real.exp (R ^ 2 / 2) * poissonPmf ‖u‖ y) * (2 * K_M * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h1 (poissonPmf_nonneg (norm_nonneg u) y))
              h2' (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (poissonPmf_nonneg (norm_nonneg u) y))
        _ = 2 * Real.exp (R ^ 2 / 2) * K_M * (poissonPmf ‖u‖ y * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2)) := by ring
    have hsum_all : Summable (fun y : ℕ => complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ)) :=
      Summable.of_norm_bounded (hsum_u2.mul_left _) hterm_bound
    have htail_cp_le : ‖∑' y : ℕ, (if T < |((y : ℝ) - r ^ 2) / r| then
        complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0)‖ ≤ ε / 8 := by
      have hsum_tail : Summable (fun y : ℕ => if T < |((y : ℝ) - r ^ 2) / r| then
          complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0) :=
        Summable.of_norm_bounded (hsum_u2.mul_left _) (fun y => by
          split_ifs
          · exact hterm_bound y
          · rw [norm_zero]; exact mul_nonneg (by positivity) (mul_nonneg (poissonPmf_nonneg (norm_nonneg u) y) (by positivity)))
      have h1 := norm_tsum_le_tsum_norm hsum_tail.norm
      have hsum_bd : Summable (fun y : ℕ => if T < |(r ^ 2 - (y : ℝ)) / r| then
          2 * Real.exp (R ^ 2 / 2) * K_M * (poissonPmf ‖u‖ y * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2)) else 0) :=
        Summable.of_nonneg_of_le (fun y => by split_ifs; exact mul_nonneg (by positivity) (mul_nonneg (poissonPmf_nonneg (norm_nonneg u) y) (by positivity)); exact le_rfl)
          (fun y => by split_ifs; exact le_rfl; exact mul_nonneg (by positivity) (mul_nonneg (poissonPmf_nonneg (norm_nonneg u) y) (by positivity)))
          (hsum_u2.mul_left _)
      have h2 : ∑' y : ℕ, ‖if T < |((y : ℝ) - r ^ 2) / r| then
            complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0‖ ≤
          2 * Real.exp (R ^ 2 / 2) * K_M * ∑' y : ℕ, (if T < |(r ^ 2 - (y : ℝ)) / r| then
            poissonPmf ‖u‖ y * (1 + ((r ^ 2 - (y : ℝ)) / r) ^ 2) else 0) := by
        rw [← tsum_mul_left]
        refine hsum_tail.norm.tsum_le_tsum (fun y => ?_) (hsum_bd.congr fun y => by split_ifs <;> ring)
        have habs_eq : |((y : ℝ) - r ^ 2) / r| = |(r ^ 2 - (y : ℝ)) / r| := by
          rw [show ((y : ℝ) - r ^ 2) / r = -((r ^ 2 - (y : ℝ)) / r) by ring, abs_neg]
        rw [habs_eq]
        split_ifs
        · exact hterm_bound y
        · simp
      have hxu4 : x_u ^ 4 ≤ 4 * (R + 2) ^ 4 := by
        have hRpos : 0 ≤ R := (ha₀.trans hR).le
        have h1' : x_u ^ 4 ≤ ((5 / 4 : ℝ) * R) ^ 4 := by
          have := pow_le_pow_left₀ (abs_nonneg x_u) hxu_abs 4
          rwa [show |x_u| ^ 4 = x_u ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]] at this
        have h2' : ((5 / 4 : ℝ) * R) ^ 4 ≤ 4 * R ^ 4 := by
          rw [mul_pow]; nlinarith [pow_nonneg hRpos 4]
        have h3' : R ^ 4 ≤ (R + 2) ^ 4 := pow_le_pow_left₀ hRpos (by linarith) 4
        linarith
      have h3 : 2 * Real.exp (R ^ 2 / 2) * K_M * ((2 * (8 * (x_u ^ 4 + 1) + 256)) / T ^ 2) ≤ C_ptail / T ^ 2 := by
        rw [mul_div_assoc']
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        dsimp [C_ptail]
        have hpos_e : 0 ≤ Real.exp (R ^ 2 / 2) * K_M := by positivity
        have hnum : 4 * (8 * (x_u ^ 4 + 1) + 256) ≤ 16 * (8 * ((R + 2) ^ 4 + 1) + 256) := by linarith
        nlinarith [hpos_e, hnum]
      exact (h1.trans h2).trans ((mul_le_mul_of_nonneg_left htail_u (by positivity)).trans (h3.trans hptail_le))
    -- Core `|v_y| ≤ T` (finite sum over `y ∈ Finset.Icc y_lo y_hi`!):
    -- Compare `∑_{|v_y| ≤ T} complexPoissonPmf u y * log(poissonM (opt n) v_y)` with
    -- `∑_{|v_y| ≤ T} (1 / r) * (2π)^{-1/2} exp(-(v_y - z)^2 / 2) * log(awgnM P v_y)` and then with the Riemann integral on `[-T, T]`!
    set y_lo : ℕ := Nat.ceil (r ^ 2 - T * r)
    set y_hi : ℕ := Nat.floor (r ^ 2 + T * r)
    have hcore_fin : ∀ y : ℕ, |((y : ℝ) - r ^ 2) / r| ≤ T ↔ y ∈ Finset.Icc y_lo y_hi := fun y => by
      rw [Finset.mem_Icc, abs_le, le_div_iff₀ hr_pos, div_le_iff₀ hr_pos]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
      · rintro ⟨h1, h2⟩
        have ha1 : r ^ 2 - T * r ≤ (y : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast h1)
        have ha2 : (y : ℝ) ≤ r ^ 2 + T * r := (by exact_mod_cast h2 : (y : ℝ) ≤ (y_hi : ℝ)).trans (Nat.floor_le (by nlinarith))
        exact ⟨by linarith, by linarith⟩
    have hcard_Icc : ((Finset.Icc y_lo y_hi).card : ℝ) ≤ (2 * T + 2) * r := by
      rw [Nat.card_Icc]
      have h1 : (y_hi : ℝ) ≤ r ^ 2 + T * r := Nat.floor_le (by nlinarith)
      have h2 : r ^ 2 - T * r ≤ (y_lo : ℝ) := Nat.le_ceil _
      by_cases hle : y_lo ≤ y_hi + 1
      · rw [Nat.cast_sub hle]; push_cast; linarith [h1, h2, hr_big]
      · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero]; positivity
    -- Replace `complexPoissonPmf u y` by `(1 / r) * φ_C(v_y - z)` and `log(poissonM)` by `log(awgnM)` on `Icc y_lo y_hi`:
    let φC : ℂ → ℂ := fun w => ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) * Complex.exp (-(w ^ 2) / 2)
    have hφC_bd : ∀ v ∈ Icc (-(T + 1)) (T + 1), ‖φC ((v : ℂ) - z)‖ ≤ Real.exp (R ^ 2) := by
      intro v _
      dsimp [φC]
      simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
      have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
      have hre : (-(((v : ℂ) - z) ^ 2) / 2).re ≤ R ^ 2 := by
        have h1 : (-(((v : ℂ) - z) ^ 2) / 2).re = -((v - z.re) ^ 2 - z.im ^ 2) / 2 := by
          simp [sq, Complex.mul_re]
        rw [h1]
        have hzi : z.im ^ 2 ≤ R ^ 2 := by
          rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz_norm) 2
        nlinarith [sq_nonneg (v - z.re)]
      exact (mul_le_mul hinv1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le zero_le_one).trans_eq (one_mul _)
    have hcore_replace : ‖(∑ y ∈ Finset.Icc y_lo y_hi,
          complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ)) -
        (∑ y ∈ Finset.Icc y_lo y_hi,
          ((1 / r : ℝ) : ℂ) * φC ((((y : ℝ) - r ^ 2) / r : ℝ) - z) *
            (Real.log (awgnM P (((y : ℝ) - r ^ 2) / r)) : ℂ))‖ ≤ ε / 8 := by
      rw [← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ y ∈ Finset.Icc y_lo y_hi,
          ‖complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) -
            ((1 / r : ℝ) : ℂ) * φC ((((y : ℝ) - r ^ 2) / r : ℝ) - z) *
              (Real.log (awgnM P (((y : ℝ) - r ^ 2) / r)) : ℂ)‖ ≤
          ε / (8 * (2 * T + 2) * r) := by
        intro y hy
        set v_y := ((y : ℝ) - r ^ 2) / r
        have hvy : |v_y| ≤ T := (hcore_fin y).mpr hy
        have hsplit : complexPoissonPmf u y * (Real.log (poissonM (opt n) v_y) : ℂ) -
            ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z) * (Real.log (awgnM P v_y) : ℂ) =
            (complexPoissonPmf u y - ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z)) *
              (Real.log (poissonM (opt n) v_y) : ℂ) +
            ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z) *
              ((Real.log (poissonM (opt n) v_y) - Real.log (awgnM P v_y) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsplit]
        have hloc_y := hloc hr_loc z hz y hvy
        have hcp_diff : ‖complexPoissonPmf u y - ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z)‖ ≤
            ε / (16 * (2 * T + 2) * M_logT * r) := by
          have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
          have h1 : complexPoissonPmf u y - ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z) =
              ((r : ℂ) * complexPoissonPmf u y - φC ((v_y : ℂ) - z)) / (r : ℂ) := by
            push_cast; field_simp [hrC]
          rw [h1, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_le_iff₀ hr_pos]
          have h2 : ε / (16 * (2 * T + 2) * M_logT * r) * r = ε / (16 * (2 * T + 2) * M_logT) := by
            field_simp [hr_pos.ne']
          rw [h2]; exact hloc_y
        have hlog_bd_y : ‖(Real.log (poissonM (opt n) v_y) : ℂ)‖ ≤ M_logT := by
          rw [Complex.norm_real, Real.norm_eq_abs]
          have h1 := (poissonM_log_linear_bound (hb_pos n) (ha_pos n) hba (opt n) v_y).2
          have hKM_le : 2 * a n + 2 * (a n) ^ 2 + 1 ≤ K_M := by
            dsimp [K_M]; have : (a n) ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ (ha_pos n).le ha_le 2; linarith
          have h2 := h1.trans (mul_le_mul hKM_le (by linarith : 1 + |v_y| ≤ 1 + T) (by positivity) hKM_pos.le)
          dsimp [M_logT]; linarith
        have ht1 : ‖(complexPoissonPmf u y - ((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z)) *
            (Real.log (poissonM (opt n) v_y) : ℂ)‖ ≤ ε / (16 * (2 * T + 2) * r) := by
          rw [norm_mul]
          calc _ ≤ (ε / (16 * (2 * T + 2) * M_logT * r)) * M_logT :=
                mul_le_mul hcp_diff hlog_bd_y (norm_nonneg _) (by positivity)
            _ = ε / (16 * (2 * T + 2) * r) := by field_simp [hMlogT_pos.ne']
        have ht2 : ‖((1 / r : ℝ) : ℂ) * φC ((v_y : ℂ) - z) *
            ((Real.log (poissonM (opt n) v_y) - Real.log (awgnM P v_y) : ℝ) : ℂ)‖ ≤
            ε / (16 * (2 * T + 2) * r) := by
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : 0 ≤ 1 / r), Real.norm_eq_abs]
          have hφ_y := hφC_bd v_y ⟨by linarith [(abs_le.mp hvy).1], by linarith [(abs_le.mp hvy).2]⟩
          have hm_y := hM_close v_y (abs_le.mp hvy)
          calc (1 / r) * ‖φC ((v_y : ℂ) - z)‖ * |Real.log (poissonM (opt n) v_y) - Real.log (awgnM P v_y)|
              ≤ (1 / r) * Real.exp (R ^ 2) * (ε / (64 * M_gauss_T)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hφ_y (by positivity)) hm_y (abs_nonneg _) (by positivity)
            _ = ε / (64 * (2 * T + 2) * r) := by
                dsimp [M_gauss_T]; field_simp [hr_pos.ne', (Real.exp_pos (R ^ 2)).ne']
            _ ≤ ε / (16 * (2 * T + 2) * r) := by
                have hpos : 0 < (2 * T + 2) * r := mul_pos (by linarith) hr_pos
                have h16 : 0 < 16 * (2 * T + 2) * r := by
                  rw [mul_assoc]; exact mul_pos (by norm_num) hpos
                exact div_le_div_of_nonneg_left hε.le h16
                  (by linarith [show 16 * (2 * T + 2) * r = 16 * ((2 * T + 2) * r) by ring,
                    show 64 * (2 * T + 2) * r = 64 * ((2 * T + 2) * r) by ring])
        have hsum_eps : ε / (16 * (2 * T + 2) * r) + ε / (16 * (2 * T + 2) * r) = ε / (8 * (2 * T + 2) * r) := by
          field_simp [hr_pos.ne', (show (0 : ℝ) < 2 * T + 2 by linarith).ne']; ring
        exact (norm_add_le _ _).trans (by linarith [ht1, ht2, hsum_eps])
      calc ∑ y ∈ Finset.Icc y_lo y_hi, _
          ≤ ∑ _y ∈ Finset.Icc y_lo y_hi, (ε / (8 * (2 * T + 2) * r)) := Finset.sum_le_sum hterm
        _ = ((Finset.Icc y_lo y_hi).card : ℝ) * (ε / (8 * (2 * T + 2) * r)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * T + 2) * r) * (ε / (8 * (2 * T + 2) * r)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
        _ = ε / 8 := by field_simp [hr_pos.ne', (show (0 : ℝ) < 2 * T + 2 by linarith).ne']
    -- Riemann sum comparison on `[-T, T]` (`∑_{Icc y_lo y_hi} (1/r) g(v_y) ≈ ∫_{-T}^T g(v) dv`):
    let g_z : ℝ → ℂ := fun v => φC ((v : ℂ) - z) * (Real.log (awgnM P v) : ℂ)
    have hgz_cont : Continuous g_z :=
      (continuous_const.mul (Complex.continuous_exp.comp
        ((((Complex.continuous_ofReal.sub continuous_const).pow 2).neg).div_const 2))).mul
        (Complex.continuous_ofReal.comp (hM_cont.log fun v => (hM_pos v).ne'))
    have hgz_bd : ∀ v ∈ Icc (-(T + 1)) (T + 1), ‖g_z v‖ ≤ Real.exp (R ^ 2) * M_logT := by
      intro v hv
      dsimp [g_z]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 := hφC_bd v hv
      have h2 : |Real.log (awgnM P v)| ≤ M_logT := by
        have hv1 : |v| ≤ T + 1 := abs_le.mpr hv
        have ha1 : a₀ ≤ A_hi := by dsimp [A_hi]; linarith
        have ha2 : a₀ ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ ha₀.le ha1 2
        have h1' : a₀ * |v| ≤ A_hi * (1 + T) := mul_le_mul ha1 (by linarith) (abs_nonneg v) hAhi_pos.le
        have h2' : A_hi * (1 + T) + A_hi ^ 2 / 2 ≤ K_M * (1 + T) := by
          dsimp [K_M]
          have hT1 : 1 ≤ 1 + T := by linarith
          have hstep : A_hi ^ 2 / 2 ≤ 2 * A_hi ^ 2 * (1 + T) := by
            calc A_hi ^ 2 / 2 = (A_hi ^ 2 / 2) * 1 := (mul_one _).symm
              _ ≤ (2 * A_hi ^ 2) * (1 + T) := mul_le_mul (by linarith [sq_nonneg A_hi]) hT1 zero_le_one (by positivity)
          have hstep2 : A_hi * (1 + T) ≤ (2 * A_hi + 1) * (1 + T) :=
            mul_le_mul_of_nonneg_right (by linarith [hAhi_pos]) (by positivity)
          linarith [show (2 * A_hi + 2 * A_hi ^ 2 + 1) * (1 + T) = (2 * A_hi + 1) * (1 + T) + 2 * A_hi ^ 2 * (1 + T) by ring]
        dsimp [M_logT]; linarith [hM_log v, h1', h2', ha2]
      exact mul_le_mul h1 h2 (abs_nonneg _) (Real.exp_pos _).le
    have hriem_C : ‖(∑ y ∈ Finset.Icc y_lo y_hi, ((1 / r : ℝ) : ℂ) * g_z (((y : ℝ) - r ^ 2) / r)) -
        ∫ v in Icc (-T) T, g_z v‖ ≤ ε / 4 := by
      have hosc : ∀ v₁ ∈ Icc (-(T + 1)) (T + 1), ∀ v₂ ∈ Icc (-(T + 1)) (T + 1),
          |v₁ - v₂| ≤ 1 / (2 * r) → ‖g_z v₁ - g_z v₂‖ ≤ ε / (16 * (2 * T + 2)) := by
        intro v₁ hv1 v₂ hv2 hdv
        have hsplit : g_z v₁ - g_z v₂ =
            (φC ((v₁ : ℂ) - z) - φC ((v₂ : ℂ) - z)) * (Real.log (awgnM P v₁) : ℂ) +
            φC ((v₂ : ℂ) - z) * ((Real.log (awgnM P v₁) - Real.log (awgnM P v₂) : ℝ) : ℂ) := by
          dsimp [g_z]; push_cast; ring
        rw [hsplit]
        have hTR2 : 0 ≤ T + R + 2 := by linarith [hT_pos, ha₀, hR]
        have hφ_lip : ‖φC ((v₁ : ℂ) - z) - φC ((v₂ : ℂ) - z)‖ ≤ (T + R + 2) * Real.exp (R ^ 2) * (1 / (2 * r)) := by
          have hderiv : ∀ w ∈ Icc (-(T + 1)) (T + 1),
              HasDerivWithinAt (fun s : ℝ => φC ((s : ℂ) - z)) (-((w : ℂ) - z) * φC ((w : ℂ) - z))
                (Icc (-(T + 1)) (T + 1)) w := fun w _ => by
            dsimp [φC]
            have h1 : HasDerivAt (fun s : ℝ => -(((s : ℂ) - z) ^ 2) / 2) (-((w : ℂ) - z)) w := by
              have ha : HasDerivAt (fun s : ℝ => (s : ℂ) - z) 1 w := (Complex.ofRealCLM.hasDerivAt).sub_const z
              have hb := ((ha.pow 2).neg).div_const 2
              refine hb.congr_deriv ?_; norm_num; ring
            exact ((h1.cexp.const_mul _).congr_deriv (by ring)).hasDerivWithinAt
          have hbd : ∀ w ∈ Icc (-(T + 1)) (T + 1), ‖-((w : ℂ) - z) * φC ((w : ℂ) - z)‖ ≤ (T + R + 2) * Real.exp (R ^ 2) := by
            intro w hw
            rw [norm_mul, norm_neg]
            have hwz : ‖(w : ℂ) - z‖ ≤ T + R + 2 := by
              calc ‖(w : ℂ) - z‖ ≤ ‖(w : ℂ)‖ + ‖z‖ := norm_sub_le _ _
                _ = |w| + ‖z‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
                _ ≤ (T + 1) + R := add_le_add (abs_le.mpr hw) hz_norm
                _ ≤ T + R + 2 := by linarith
            exact mul_le_mul hwz (hφC_bd w hw) (norm_nonneg _) hTR2
          have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd (convex_Icc _ _) hv2 hv1
          rw [Real.norm_eq_abs] at hmvt
          exact hmvt.trans (mul_le_mul_of_nonneg_left hdv (mul_nonneg hTR2 (Real.exp_pos _).le))
        have ht1 : ‖(φC ((v₁ : ℂ) - z) - φC ((v₂ : ℂ) - z)) * (Real.log (awgnM P v₁) : ℂ)‖ ≤ ε / (32 * (2 * T + 2)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hlog_y : |Real.log (awgnM P v₁)| ≤ M_logT := by
            have hv1' : |v₁| ≤ T + 1 := abs_le.mpr hv1
            have ha1 : a₀ ≤ A_hi := by dsimp [A_hi]; linarith
            have ha2 : a₀ ^ 2 ≤ A_hi ^ 2 := pow_le_pow_left₀ ha₀.le ha1 2
            have h1' : a₀ * |v₁| ≤ A_hi * (1 + T) := mul_le_mul ha1 (by linarith) (abs_nonneg v₁) hAhi_pos.le
            have h2' : A_hi * (1 + T) + A_hi ^ 2 / 2 ≤ K_M * (1 + T) := by
              dsimp [K_M]
              have hT1 : 1 ≤ 1 + T := by linarith
              have hstep : A_hi ^ 2 / 2 ≤ 2 * A_hi ^ 2 * (1 + T) := by
                calc A_hi ^ 2 / 2 = (A_hi ^ 2 / 2) * 1 := (mul_one _).symm
                  _ ≤ (2 * A_hi ^ 2) * (1 + T) := mul_le_mul (by linarith [sq_nonneg A_hi]) hT1 zero_le_one (by positivity)
              have hstep2 : A_hi * (1 + T) ≤ (2 * A_hi + 1) * (1 + T) :=
                mul_le_mul_of_nonneg_right (by linarith [hAhi_pos]) (by positivity)
              linarith [show (2 * A_hi + 2 * A_hi ^ 2 + 1) * (1 + T) = (2 * A_hi + 1) * (1 + T) + 2 * A_hi ^ 2 * (1 + T) by ring]
            dsimp [M_logT]; linarith [hM_log v₁, h1', h2', ha2]
          have hreq' : 32 * (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) / ε + 1 ≤ r :=
            ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr_ge
          have h32 : 32 * (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) ≤ r * ε :=
            (div_le_iff₀ hε).mp (by linarith)
          calc _ ≤ ((T + R + 2) * Real.exp (R ^ 2) * (1 / (2 * r))) * M_logT :=
                mul_le_mul hφ_lip hlog_y (abs_nonneg _) (mul_nonneg (mul_nonneg hTR2 (Real.exp_pos _).le) (by positivity))
            _ = (T + R + 2) * M_logT * Real.exp (R ^ 2) / (2 * r) := by ring
            _ ≤ ε / (32 * (2 * T + 2)) := by
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hpos : 0 ≤ (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) :=
                  mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hTR2) (by positivity)) (Real.exp_pos _).le
                linarith [h32, hpos]
        have ht2 : ‖φC ((v₂ : ℂ) - z) * ((Real.log (awgnM P v₁) - Real.log (awgnM P v₂) : ℝ) : ℂ)‖ ≤ ε / (32 * (2 * T + 2)) := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hdist : dist v₁ v₂ < δ_riem := by
            rw [Real.dist_eq]
            have hreq' : 1 / δ_riem + 4 ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr_ge
            have h1d : 1 ≤ r * δ_riem := (div_le_iff₀ hδr_pos).mp (show 1 / δ_riem ≤ r by linarith)
            have : 1 / (2 * r) < δ_riem := by rw [div_lt_iff₀ (by positivity)]; linarith [h1d, hδr_pos, hr_pos]
            exact hdv.trans_lt this
          have hlog_d : |Real.log (awgnM P v₁) - Real.log (awgnM P v₂)| ≤ η_riem :=
            (Real.dist_eq _ _ ▸ hδr v₁ hv1 v₂ hv2 hdist).le
          calc _ ≤ Real.exp (R ^ 2) * η_riem := mul_le_mul (hφC_bd v₂ hv2) hlog_d (abs_nonneg _) (Real.exp_pos _).le
            _ = ε / (32 * (2 * T + 2)) := by
                dsimp [η_riem]; field_simp [(Real.exp_pos (R ^ 2)).ne', (show (0 : ℝ) < 2 * T + 2 by linarith).ne']
        have hsum_e : ε / (32 * (2 * T + 2)) + ε / (32 * (2 * T + 2)) = ε / (16 * (2 * T + 2)) := by
          field_simp [(show (0 : ℝ) < 2 * T + 2 by linarith).ne']; ring
        exact (norm_add_le _ _).trans (by linarith [ht1, ht2, hsum_e])
      have hriem := riemann_sum_Icc_approx (T := T) (r := r) (B := Real.exp (R ^ 2) * M_logT)
        (ω := ε / (16 * (2 * T + 2))) hT_ge1 (by linarith [hr_big]) (by positivity) (by positivity)
        hgz_cont hgz_bd hosc
      have hpart1 : (2 * T + 2) * (ε / (16 * (2 * T + 2))) = ε / 16 := by
        field_simp [(show (0 : ℝ) < 2 * T + 2 by linarith).ne']
      have hpart2 : 4 * (Real.exp (R ^ 2) * M_logT) / r ≤ ε / 8 := by
        have hreq' : 32 * (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) / ε + 1 ≤ r :=
          ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hr_ge
        have h32 : 32 * (2 * T + 2) * (T + R + 2) * M_logT * Real.exp (R ^ 2) ≤ r * ε :=
          (div_le_iff₀ hε).mp (by linarith)
        rw [div_le_iff₀ hr_pos]
        have hfac : 1 ≤ (2 * T + 2) * (T + R + 2) := by nlinarith [hT_ge1, show 0 ≤ R by linarith]
        have hpos_e : 0 ≤ M_logT * Real.exp (R ^ 2) := by positivity
        have h32' : 32 * (M_logT * Real.exp (R ^ 2)) ≤ 32 * ((2 * T + 2) * (T + R + 2)) * (M_logT * Real.exp (R ^ 2)) := by
          nlinarith [hfac, hpos_e]
        linarith [h32, h32']
      linarith [hriem, hpart1, hpart2]
    -- Gaussian integral tail `‖∫_{(Icc (-T) T)ᶜ} g_z‖ ≤ ε / 8`:
    have hgtail_C : ‖(∫ v in Icc (-T) T, g_z v) - ∫ v : ℝ, g_z v‖ ≤ ε / 8 := by
      have hgz_norm_le : ∀ v : ℝ, ‖g_z v‖ ≤ Real.exp (R ^ 2) * (A_hi * |v| + A_hi ^ 2 / 2) * Real.exp (-(v ^ 2) / 4) := by
        intro v
        dsimp [g_z, φC]
        simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_exp]
        have hinv1 : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith [Real.two_le_pi]))
        have hre : (-(((v : ℂ) - z) ^ 2) / 2).re ≤ R ^ 2 - v ^ 2 / 4 := by
          have h1 : (-(((v : ℂ) - z) ^ 2) / 2).re = -((v - z.re) ^ 2 - z.im ^ 2) / 2 := by
            simp [sq, Complex.mul_re]
          rw [h1]
          have hzr : z.re ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm z).trans hz_norm) 2
          have hzi : z.im ^ 2 ≤ R ^ 2 := by
            rw [← sq_abs z.im]; exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm z).trans hz_norm) 2
          have htri : v ^ 2 / 2 ≤ (v - z.re) ^ 2 + z.re ^ 2 := by nlinarith [sq_nonneg (v - 2 * z.re)]
          linarith
        have hlog_v : |Real.log (awgnM P v)| ≤ A_hi * |v| + A_hi ^ 2 / 2 := by
          have := hM_log v; dsimp [A_hi]; nlinarith [abs_nonneg v]
        have h1 : (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp ((-(((v : ℂ) - z) ^ 2) / 2).re) ≤
            Real.exp (R ^ 2) * Real.exp (-(v ^ 2) / 4) := by
          calc _ ≤ 1 * Real.exp (R ^ 2 - v ^ 2 / 4) :=
                mul_le_mul hinv1 (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le zero_le_one
            _ = Real.exp (R ^ 2) * Real.exp (-(v ^ 2) / 4) := by
                rw [one_mul, sub_eq_add_neg, neg_div, Real.exp_add]
        have := mul_le_mul h1 hlog_v (abs_nonneg _) (by positivity)
        linarith
      have hint_gz : Integrable g_z volume :=
        hint_gtail.mono' hgz_cont.aestronglyMeasurable (Eventually.of_forall hgz_norm_le)
      have hcompl_eq : (∫ v in Icc (-T) T, g_z v) - ∫ v : ℝ, g_z v = -∫ v in (Icc (-T) T)ᶜ, g_z v := by
        have hadd := integral_add_compl (s := Icc (-T) T) measurableSet_Icc hint_gz
        calc (∫ v in Icc (-T) T, g_z v) - ∫ v : ℝ, g_z v
            = (∫ v in Icc (-T) T, g_z v) - ((∫ v in Icc (-T) T, g_z v) + ∫ v in (Icc (-T) T)ᶜ, g_z v) := by rw [hadd]
          _ = -∫ v in (Icc (-T) T)ᶜ, g_z v := by abel
      rw [hcompl_eq, norm_neg]
      exact (norm_integral_le_integral_norm _).trans
        ((setIntegral_mono_on hint_gz.norm.integrableOn hint_gtail.integrableOn measurableSet_Icc.compl
          fun v _ => hgz_norm_le v).trans hgtail_le)
    -- Combine all pieces (`ε/8 + ε/8 + ε/8 + ε/4 + ε/8 = 3ε/4 < ε`)!
    have hsplit_tsum : ∑' y : ℕ, complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) =
        (∑ y ∈ Finset.Icc y_lo y_hi, complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ)) +
        (∑' y : ℕ, if T < |((y : ℝ) - r ^ 2) / r| then
          complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0) := by
      have hcore_eq : ∑' y : ℕ, (if |((y : ℝ) - r ^ 2) / r| ≤ T then
            complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0) =
          ∑ y ∈ Finset.Icc y_lo y_hi, complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) := by
        rw [tsum_eq_sum (s := Finset.Icc y_lo y_hi) fun y hy => if_neg (mt (hcore_fin y).mp hy)]
        exact Finset.sum_congr rfl fun y hy => if_pos ((hcore_fin y).mpr hy)
      rw [← hcore_eq]
      have hsc : Summable (fun y : ℕ => if |((y : ℝ) - r ^ 2) / r| ≤ T then
          complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc y_lo y_hi) fun y hy => if_neg (mt (hcore_fin y).mp hy)
      have hst : Summable (fun y : ℕ => if T < |((y : ℝ) - r ^ 2) / r| then
          complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0) := by
        refine (hsum_all.sub hsc).congr fun y => ?_
        by_cases h : |((y : ℝ) - r ^ 2) / r| ≤ T
        · rw [if_pos h, if_neg (not_lt.mpr h), sub_self]
        · rw [if_neg h, if_pos (lt_of_not_ge h), sub_zero]
      rw [← Summable.tsum_add hsc hst]
      congr 1; ext y; by_cases h : |((y : ℝ) - r ^ 2) / r| ≤ T
      · rw [if_pos h, if_neg (not_lt.mpr h), add_zero]
      · rw [if_neg h, if_pos (lt_of_not_ge h), zero_add]
    rw [dist_eq_norm, norm_sub_rev]
    dsimp [D_n, poissonCenteredDivC, awgnDivC]
    rw [hsplit_tsum]
    set S_c := ∑ y ∈ Finset.Icc y_lo y_hi, complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ)
    set S_t := ∑' y : ℕ, if T < |((y : ℝ) - r ^ 2) / r| then
      complexPoissonPmf u y * (Real.log (poissonM (opt n) (((y : ℝ) - r ^ 2) / r)) : ℂ) else 0
    set S_r := ∑ y ∈ Finset.Icc y_lo y_hi, ((1 / r : ℝ) : ℂ) * g_z (((y : ℝ) - r ^ 2) / r)
    set I_T := ∫ v in Icc (-T) T, g_z v
    set I_all := ∫ v : ℝ, g_z v
    have hcore_C' : ‖S_c - S_r‖ ≤ ε / 8 := by
      simpa only [S_c, S_r, g_z, mul_assoc] using hcore_replace
    have hrew_tot : (u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - (S_c + S_t)) - (z ^ 2 / 2 - I_all) =
        (u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2) - S_t - (S_c - S_r) - (S_r - I_T) - (I_T - I_all) := by
      ring
    rw [hrew_tot]
    have htri1 := norm_sub_le ((u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2) - S_t - (S_c - S_r) - (S_r - I_T)) (I_T - I_all)
    have htri2 := norm_sub_le ((u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2) - S_t - (S_c - S_r)) (S_r - I_T)
    have htri3 := norm_sub_le ((u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2) - S_t) (S_c - S_r)
    have htri4 := norm_sub_le (u * Complex.log (u / (r ^ 2 : ℂ)) - u + (r ^ 2 : ℂ) - z ^ 2 / 2) S_t
    linarith [htri1, htri2, htri3, htri4, hpart_u, htail_cp_le, hcore_C', hriem_C, hgtail_C]
  exact hD_unif

set_option maxHeartbeats 400000 in
/-- At fixed limiting root width, the Poisson capacities converge to the
capacity of the Gaussian limit of the centered optimal input laws. -/
theorem dtpcCapNats_tendsto_awgnCap {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : a₀ < R)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P)) :
    Tendsto (fun n => dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2))
      atTop (nhds (awgnCap P)) := by
  let D_n : ℕ → ℂ → ℂ := fun n z => poissonCenteredDivC (opt n) z
  have hD_unif : TendstoUniformlyOn D_n (awgnDivC P) atTop (closedBall (0 : ℂ) R) :=
    poissonCenteredDivC_tendsto_uniform ha₀ hR hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- `t ↦ awgnDiv P t` is continuous (restriction of entire `awgnDivC P`), so truncate to `[-R, R]` as a BCF:
  have hdiv_cont : Continuous (awgnDiv P) := by
    have ⟨hd, hr⟩ := awgnDivC_differentiable_and_real ha₀.le hP_supp
    have heq : awgnDiv P = fun t : ℝ => (awgnDivC P (t : ℂ)).re := by ext t; rw [hr t, Complex.ofReal_re]
    rw [heq]; exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
  obtain ⟨M_d, hMd⟩ := isCompact_Icc (a := -R) (b := R) |>.exists_bound_of_continuousOn hdiv_cont.continuousOn
  set Md : ℝ := max M_d 1
  let dBCF : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
    ⟨fun t => awgnDiv P (max (-R) (min R t)), by fun_prop⟩ (2 * Md)
    (fun x y => by
      have hbd : ∀ t : ℝ, |awgnDiv P (max (-R) (min R t))| ≤ Md := fun t => by
        have hmem : max (-R) (min R t) ∈ Icc (-R) R := ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        exact (Real.norm_eq_abs _ ▸ hMd _ hmem).trans (le_max_left _ _)
      dsimp only [ContinuousMap.coe_mk]; rw [Real.dist_eq]; exact (abs_sub _ _).trans (by linarith [hbd x, hbd y]))
  have hd_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hP_tend) dBCF
  have hd_eq_P : ∫ t, dBCF t ∂(P : Measure ℝ) = awgnCap P := by
    unfold awgnCap
    refine integral_congr_ae ?_
    have hae : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-a₀) a₀ := by rw [ae_iff]; convert hP_supp using 2
    filter_upwards [hae] with t ht
    change awgnDiv P (max (-R) (min R t)) = awgnDiv P t
    rw [min_eq_right (by linarith [ht.2]), max_eq_right (by linarith [ht.1])]
  rw [hd_eq_P] at hd_tend
  have hev1 := (Metric.tendstoUniformlyOn_iff.mp hD_unif) (ε / 2) (half_pos hε)
  have hev2 : ∀ᶠ n in atTop, dist (∫ t, dBCF t ∂(centeredPrior (opt n) : Measure ℝ)) (awgnCap P) < ε / 2 :=
    (Metric.tendsto_atTop.mp hd_tend) (ε / 2) (half_pos hε) |> fun ⟨N, hN⟩ =>
      (eventually_ge_atTop N).mono fun n hn => hN n hn
  have hev3 : ∀ᶠ n in atTop, a n ≤ R := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) (R - a₀) (by linarith)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := Real.dist_eq (a n) a₀ ▸ hN n hn
    linarith [(abs_lt.mp h1).2]
  have hev := (hev1.and hev2).and hev3
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨⟨hD_n, hd_n⟩, ha_R⟩ := hN n hn
  -- Evaluate `∫ dBCF ∂(centeredPrior (opt n))` as `∑ i, w_i * awgnDiv P t_i` and compare with `C_n = ∑ i, w_i * D_n(t_i).re`!
  have hint_d : ∫ t, dBCF t ∂(centeredPrior (opt n) : Measure ℝ) =
      ∑ i : Fin (opt n).k, (opt n).w.pmf i * awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i)) := by
    unfold centeredPrior
    have hind : ∀ s_set : Finset (Fin (opt n).k),
        ∫ t, dBCF t ∂(∑ i ∈ s_set, ENNReal.ofReal ((opt n).w.pmf i) •
          Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) =
        ∑ i ∈ s_set, (opt n).w.pmf i * dBCF (intensityToCentered (b n) (a n) ((opt n).pts i)) := by
      intro s_set
      induction s_set using Finset.induction_on with
      | empty => simp
      | @insert i s_set hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi]
        have hint_i : Integrable (fun t => dBCF t)
            (ENNReal.ofReal ((opt n).w.pmf i) • Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) :=
          Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne
        have hint_s : Integrable (fun t => dBCF t)
            (∑ j ∈ s_set, ENNReal.ofReal ((opt n).w.pmf j) • Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts j))) := by
          clear ih hi
          induction s_set using Finset.induction_on with
          | empty => simp [integrable_zero_measure]
          | @insert j t hj iht =>
            rw [Finset.sum_insert hj]
            exact Integrable.add_measure
              (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne) iht
        rw [integral_add_measure hint_i hint_s, ih, integral_smul_measure, integral_dirac,
          ENNReal.toReal_ofReal ((opt n).w.nonneg i), smul_eq_mul]
    change ∫ t, dBCF t ∂(∑ i ∈ Finset.univ, ENNReal.ofReal ((opt n).w.pmf i) •
      Measure.dirac (intensityToCentered (b n) (a n) ((opt n).pts i))) = _
    rw [hind Finset.univ]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hmem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
    have hd_i : dBCF (intensityToCentered (b n) (a n) ((opt n).pts i)) =
        awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i)) := by
      change awgnDiv P (max (-R) (min R _)) = awgnDiv P _
      rw [min_eq_right (hmem.2.trans ha_R), max_eq_right (by linarith [hmem.1])]
    rw [hd_i]
  have hCn_sum : dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) =
      ∑ i : Fin (opt n).k, (opt n).w.pmf i * (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re := by
    have hconst : ∀ i : Fin (opt n).k,
        (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re =
        dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) := by
      intro i
      have hmem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
      have hre := poissonCenteredKKTC_real_eq (hb_pos n) (ha_pos n) (opt n)
        (t := intensityToCentered (b n) (a n) ((opt n).pts i)) (by linarith [hb_pos n, ha_pos n, hmem.1])
      have h0 := poissonCenteredKKT_eq_zero_of_atom (hb_pos n).le (opt n) i
      rw [h0, Complex.ofReal_zero] at hre
      have hsub : poissonCenteredKKTC (opt n) ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ) =
          D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ) -
          (dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) : ℂ) := rfl
      rw [hsub] at hre
      have := congrArg Complex.re hre
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.zero_re] at this
      linarith
    simp_rw [hconst, ← Finset.sum_mul, (opt n).w.sum_one, one_mul]
  have hdiff_C : |dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) -
      ∫ t, dBCF t ∂(centeredPrior (opt n) : Measure ℝ)| < ε / 2 := by
    rw [hCn_sum, hint_d, ← Finset.sum_sub_distrib]
    calc |∑ i : Fin (opt n).k, ((opt n).w.pmf i * (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re -
          (opt n).w.pmf i * awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i)))|
        ≤ ∑ i : Fin (opt n).k, (opt n).w.pmf i *
            |(D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re -
              awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [← mul_sub, abs_mul, abs_of_nonneg ((opt n).w.nonneg i)]
      _ < ∑ i : Fin (opt n).k, (opt n).w.pmf i * (ε / 2) := by
          -- Strict inequality since `∑ w_i = 1 > 0`!
          have hne : (Finset.univ : Finset (Fin (opt n).k)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have := (opt n).w.sum_one; rw [hemp, Finset.sum_empty] at this; linarith
          -- Wait: `w_i` could be 0 for some `i`, so pick `i₀` with `w_i₀ > 0`!
          have hex_pos : ∃ i₀ : Fin (opt n).k, 0 < (opt n).w.pmf i₀ := by
            by_contra hall; push_neg at hall
            have h0 : ∑ i : Fin (opt n).k, (opt n).w.pmf i ≤ 0 :=
              Finset.sum_nonpos fun i _ => hall i
            linarith [(opt n).w.sum_one]
          obtain ⟨i₀, hi₀⟩ := hex_pos
          refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
          · have hmem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
            have hball : ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
              rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
              exact (abs_le.mpr hmem).trans ha_R
            have hclose := hD_n _ hball
            rw [dist_eq_norm, norm_sub_rev] at hclose
            have hre_div := (awgnDivC_differentiable_and_real ha₀.le hP_supp).2 (intensityToCentered (b n) (a n) ((opt n).pts i))
            have hre_diff : |(D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re -
                awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i))| < ε / 2 := by
              have heq : (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re -
                  awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i)) =
                  (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ) -
                    awgnDivC P ((intensityToCentered (b n) (a n) ((opt n).pts i) : ℝ) : ℂ)).re := by
                rw [hre_div, Complex.sub_re, Complex.ofReal_re]
              rw [heq]; exact (Complex.abs_re_le_norm _).trans_lt hclose
            exact mul_le_mul_of_nonneg_left hre_diff.le ((opt n).w.nonneg i)
          · have hmem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i₀).1 ((opt n).pts_mem i₀).2
            have hball : ((intensityToCentered (b n) (a n) ((opt n).pts i₀) : ℝ) : ℂ) ∈ closedBall (0 : ℂ) R := by
              rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
              exact (abs_le.mpr hmem).trans ha_R
            have hclose := hD_n _ hball
            rw [dist_eq_norm, norm_sub_rev] at hclose
            have hre_div := (awgnDivC_differentiable_and_real ha₀.le hP_supp).2 (intensityToCentered (b n) (a n) ((opt n).pts i₀))
            have hre_diff : |(D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i₀) : ℝ) : ℂ)).re -
                awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i₀))| < ε / 2 := by
              have heq : (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i₀) : ℝ) : ℂ)).re -
                  awgnDiv P (intensityToCentered (b n) (a n) ((opt n).pts i₀)) =
                  (D_n n ((intensityToCentered (b n) (a n) ((opt n).pts i₀) : ℝ) : ℂ) -
                    awgnDivC P ((intensityToCentered (b n) (a n) ((opt n).pts i₀) : ℝ) : ℂ)).re := by
                rw [hre_div, Complex.sub_re, Complex.ofReal_re]
              rw [heq]; exact (Complex.abs_re_le_norm _).trans_lt hclose
            exact mul_lt_mul_of_pos_left hre_diff hi₀
      _ = ε / 2 := by rw [← Finset.sum_mul, (opt n).w.sum_one, one_mul]
  rw [Real.dist_eq] at hd_n ⊢
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

set_option maxHeartbeats 400000 in
/-- **Uniform Complex Convergence on `closedBall (0 : ℂ) R`:**
    Suppose `b_n → ∞`, `a_n → a₀ > 0`, and `centeredPrior (opt n) → P` weakly (`P` supported on `[-a₀, a₀]`).
    Then for every `R > a₀`, `poissonCenteredKKTC (opt n) z → awgnDivC P z - (awgnCap P : ℂ)`
    uniformly on `closedBall (0 : ℂ) R`! -/
theorem poissonCenteredKKTC_tendsto_uniform {a₀ R : ℝ} (ha₀ : 0 < a₀) (hR : a₀ < R)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P)) :
    TendstoUniformlyOn (fun n z => poissonCenteredKKTC (opt n) z)
      (fun z => awgnDivC P z - (awgnCap P : ℂ)) atTop (closedBall (0 : ℂ) R) := by
  let D_n : ℕ → ℂ → ℂ := fun n z => poissonCenteredDivC (opt n) z
  have hD_unif : TendstoUniformlyOn D_n (awgnDivC P) atTop (closedBall (0 : ℂ) R) :=
    poissonCenteredDivC_tendsto_uniform ha₀ hR hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend
  have hC_tend := dtpcCapNats_tendsto_awgnCap ha₀ hR hb_pos ha_pos hb_tend ha_tend
    opt hP_supp hP_tend
  -- Combine `hD_unif` and `hC_tend`!
  rw [Metric.tendstoUniformlyOn_iff] at hD_unif ⊢
  intro ε hε
  have hev1 := hD_unif (ε / 2) (half_pos hε)
  have hev2 : ∀ᶠ n in atTop,
      |dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) - awgnCap P| < ε / 2 :=
    (Metric.tendsto_atTop.mp hC_tend) (ε / 2) (half_pos hε) |> fun ⟨N, hN⟩ =>
      (eventually_ge_atTop N).mono fun n hn => Real.dist_eq _ _ ▸ hN n hn
  filter_upwards [hev1, hev2] with n h1 h2 z hz
  have hz1 := h1 z hz
  rw [dist_eq_norm] at hz1 ⊢
  have hrew : (awgnDivC P z - (awgnCap P : ℂ)) - poissonCenteredKKTC (opt n) z =
      (awgnDivC P z - D_n n z) +
      ((dtpcCapNats ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2) (2 * a n * b n + (a n) ^ 2) - awgnCap P : ℝ) : ℂ) := by
    unfold poissonCenteredKKTC; dsimp [D_n, poissonCenteredDivC]; push_cast; ring
  rw [hrew]
  refine (norm_add_le _ _).trans_lt ?_
  rw [Complex.norm_real, Real.norm_eq_abs]; linarith

/-- **Uniform `C^m` Convergence for EVERY `m : ℕ` (via Cauchy's Derivative Estimate):**
    Under the hypotheses of `poissonCenteredKKTC_tendsto_uniform`, for every `m : ℕ` and every
    `ε > 0`, eventually `poissonCenteredKKT (opt n)` is `C^m` on `[-a₀, a₀]` (in fact on `(-a₀ - 1/2, a₀ + 1/2)`)
    and `|iteratedDeriv m (poissonCenteredKKT (opt n)) t - iteratedDeriv m (awgnKKTGap P) t| ≤ ε`
    uniformly for all `t ∈ [-a₀, a₀]`! -/
theorem poissonCenteredKKT_Cm_tendsto {a₀ : ℝ} (ha₀ : 0 < a₀)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P))
    (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ k ≤ m, ContinuousOn (iteratedDeriv k (poissonCenteredKKT (opt n))) (Icc (-(a n)) (a n))) ∧
      (∀ k ≤ m, DifferentiableOn ℝ (iteratedDeriv k (poissonCenteredKKT (opt n))) (Ioo (-(a n)) (a n))) ∧
      ∀ t ∈ Ioo (-(a n)) (a n),
        |iteratedDeriv m (poissonCenteredKKT (opt n)) t - iteratedDeriv m (awgnKKTGap P) t| ≤ ε := by
  set R : ℝ := a₀ + 3
  have hR : a₀ < R := by dsimp [R]; linarith
  have hunif := poissonCenteredKKTC_tendsto_uniform ha₀ hR hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend
  have ⟨hP_diff, hP_real⟩ := awgnDivC_differentiable_and_real ha₀.le hP_supp
  have hP_gap_diff : Differentiable ℂ (fun z => awgnDivC P z - (awgnCap P : ℂ)) :=
    hP_diff.sub (differentiable_const _)
  have hr_tend : Tendsto (fun n => b n + a n / 2) atTop atTop := hb_tend.atTop_add (ha_tend.div_const 2)
  have ha_ev : ∀ᶠ n in atTop, a n ≤ a₀ + 1 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    have h1 := Real.dist_eq (a n) a₀ ▸ hN n hn
    linarith [(abs_lt.mp h1).2]
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hev_unif := (Metric.tendstoUniformlyOn_iff.mp hunif) (ε / (m.factorial : ℝ)) (by positivity)
  filter_upwards [hev_unif, ha_ev, hr_tend.eventually (eventually_ge_atTop (4 * (R + (a₀ + 1) + 2)))] with n hunif_n ha_le hr_ge
  have hana_n : AnalyticOnNhd ℂ (poissonCenteredKKTC (opt n)) (closedBall (0 : ℂ) R) :=
    poissonCenteredKKTC_analytic (by dsimp [R]; positivity) (hb_pos n) (ha_pos n) (by linarith) (opt n)
  -- On `Ioo (-(a n)) (a n)`, `poissonCenteredKKT (opt n)` agrees with `t ↦ (poissonCenteredKKTC (opt n) (t : ℂ)).re`!
  -- In fact, since `poissonCenteredKKTC (opt n)` is real-valued on `Icc (-(a n)) (a n)`, its real `iteratedDeriv k`
  -- on `Ioo (-(a n)) (a n)` equals `(iteratedDeriv k (poissonCenteredKKTC (opt n)) (t : ℂ)).re`!
  have hreal_wide : ∀ t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2),
      poissonCenteredKKT (opt n) t = (poissonCenteredKKTC (opt n) (t : ℂ)).re := fun t ht => by
    rw [poissonCenteredKKTC_real_eq (hb_pos n) (ha_pos n) (opt n) (by linarith [ht.1, ha_le, hr_ge, ha₀]),
      Complex.ofReal_re]
  have hsub_ball_wide : ∀ t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2), closedBall (t : ℂ) 1 ⊆ closedBall (0 : ℂ) R := by
    intro t ht z hz
    rw [mem_closedBall_iff_norm, sub_zero]
    have h1 : ‖z - (t : ℂ)‖ ≤ 1 := mem_closedBall_iff_norm.mp hz
    have h2 : ‖z‖ ≤ ‖z - (t : ℂ)‖ + ‖(t : ℂ)‖ := by
      calc ‖z‖ = ‖(z - (t : ℂ)) + (t : ℂ)‖ := by ring_nf
        _ ≤ _ := norm_add_le _ _
    rw [Complex.norm_real, Real.norm_eq_abs] at h2
    have ht_abs : |t| ≤ a₀ + 3 / 2 := abs_le.mpr ⟨by linarith [ht.1, ha_le], by linarith [ht.2, ha_le]⟩
    dsimp [R]; linarith
  have hana_iter : ∀ (F : ℂ → ℂ) (s : Set ℂ), AnalyticOnNhd ℂ F s → ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k F) s := by
    intro F s hF k
    induction k with
    | zero => simpa [iteratedDeriv_zero] using hF
    | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
  have hiter_re : ∀ (F : ℂ → ℂ), AnalyticOnNhd ℂ F (closedBall (0 : ℂ) R) →
      ∀ k : ℕ, ∀ t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2),
        iteratedDeriv k (fun s : ℝ => (F (s : ℂ)).re) t = (iteratedDeriv k F (t : ℂ)).re := by
    intro F hF k
    induction k with
    | zero => intro t _; simp
    | succ k ih =>
      intro t ht
      rw [iteratedDeriv_succ, iteratedDeriv_succ]
      have hcongr : iteratedDeriv k (fun s : ℝ => (F (s : ℂ)).re) =ᶠ[nhds t]
          fun s : ℝ => (iteratedDeriv k F (s : ℂ)).re :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => ih s hs
      rw [hcongr.deriv_eq]
      have hana_k : AnalyticOnNhd ℂ (iteratedDeriv k F) (closedBall (0 : ℂ) R) :=
        hana_iter F _ hF k
      have ht_mem : (t : ℂ) ∈ closedBall (0 : ℂ) R :=
        hsub_ball_wide t ht (mem_closedBall_self zero_le_one)
      have hd : HasDerivAt (iteratedDeriv k F) (deriv (iteratedDeriv k F) (t : ℂ)) (t : ℂ) :=
        (hana_k (t : ℂ) ht_mem).differentiableAt.hasDerivAt
      have hd_re : HasDerivAt (fun s : ℝ => (iteratedDeriv k F (s : ℂ)).re)
          ((deriv (iteratedDeriv k F) (t : ℂ)).re) t :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by simpa using hd.comp_ofReal)
      exact hd_re.deriv
  have hP_ana : AnalyticOnNhd ℂ (fun z => awgnDivC P z - (awgnCap P : ℂ)) (closedBall (0 : ℂ) R) :=
    (hP_gap_diff.differentiableOn.analyticOnNhd isOpen_univ).mono (subset_univ _)
  have hP_re_eq : awgnKKTGap P = fun s : ℝ => (awgnDivC P (s : ℂ) - (awgnCap P : ℂ)).re := by
    ext s; unfold awgnKKTGap; rw [hP_real s, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  have hiter_n : ∀ k : ℕ, ∀ t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2),
      iteratedDeriv k (poissonCenteredKKT (opt n)) t =
      (iteratedDeriv k (poissonCenteredKKTC (opt n)) (t : ℂ)).re := by
    intro k t ht
    have hcongr : poissonCenteredKKT (opt n) =ᶠ[nhds t] fun s : ℝ => (poissonCenteredKKTC (opt n) (s : ℂ)).re :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => hreal_wide s hs
    rw [hcongr.iteratedDeriv_eq k, hiter_re _ hana_n k t ht]
  refine ⟨?_, ?_, ?_⟩
  · intro k _
    have hcont : ContinuousOn (fun s : ℝ => (iteratedDeriv k (poissonCenteredKKTC (opt n)) (s : ℂ)).re)
        (Icc (-(a n)) (a n)) :=
      Complex.continuous_re.comp_continuousOn
        ((hana_iter _ _ hana_n k).continuousOn.comp Complex.continuous_ofReal.continuousOn
          (fun t ht => hsub_ball_wide t ⟨by linarith [ht.1], by linarith [ht.2]⟩ (mem_closedBall_self zero_le_one)))
    exact hcont.congr fun t ht => hiter_n k t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro k _ t ht
    have ht_w : t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hana_k := hana_iter _ _ hana_n k
    have hcongr : iteratedDeriv k (poissonCenteredKKT (opt n)) =ᶠ[nhds t]
        fun s : ℝ => (iteratedDeriv k (poissonCenteredKKTC (opt n)) (s : ℂ)).re :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht_w) fun s hs => hiter_n k s hs
    have hd : DifferentiableAt ℝ (fun s : ℝ => (iteratedDeriv k (poissonCenteredKKTC (opt n)) (s : ℂ)).re) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by
        simpa using ((hana_k (t : ℂ) (hsub_ball_wide t ht_w (mem_closedBall_self zero_le_one))).differentiableAt.hasDerivAt).comp_ofReal)).differentiableAt
    exact (hd.congr_of_eventuallyEq hcongr).differentiableWithinAt
  · intro t ht
    have ht_w : t ∈ Ioo (-(a n) - 1 / 2) (a n + 1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [hiter_n m t ht_w, hP_re_eq, hiter_re _ hP_ana m t ht_w]
    have hsub := hsub_ball_wide t ht_w
    have hdiff_F : DiffContOnCl ℂ (fun z => poissonCenteredKKTC (opt n) z - (awgnDivC P z - (awgnCap P : ℂ)))
        (ball (t : ℂ) 1) :=
      ⟨((hana_n.sub hP_ana).mono (ball_subset_closedBall.trans hsub)).differentiableOn, by
        rw [closure_ball (t : ℂ) one_ne_zero]; exact ((hana_n.sub hP_ana).mono hsub).continuousOn⟩
    have hsph : ∀ z ∈ sphere (t : ℂ) 1,
        ‖poissonCenteredKKTC (opt n) z - (awgnDivC P z - (awgnCap P : ℂ))‖ ≤ ε / (m.factorial : ℝ) := by
      intro z hz
      have hmem : z ∈ closedBall (0 : ℂ) R := hsub (sphere_subset_closedBall hz)
      have h1 := hunif_n z hmem
      rw [dist_eq_norm, norm_sub_rev] at h1
      exact h1.le
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m zero_lt_one hdiff_F hsph
    rw [one_pow, div_one, mul_div_cancel₀ _ hfac_pos.ne'] at hcauchy
    have hiter_sub : iteratedDeriv m (fun z => poissonCenteredKKTC (opt n) z - (awgnDivC P z - (awgnCap P : ℂ))) (t : ℂ) =
        iteratedDeriv m (poissonCenteredKKTC (opt n)) (t : ℂ) -
        iteratedDeriv m (fun z => awgnDivC P z - (awgnCap P : ℂ)) (t : ℂ) := by
      have h1 : ContDiffAt ℂ m (poissonCenteredKKTC (opt n)) (t : ℂ) :=
        (hana_n (t : ℂ) (hsub (mem_closedBall_self zero_le_one))).contDiffAt.of_le le_top
      have h2 : ContDiffAt ℂ m (fun z => awgnDivC P z - (awgnCap P : ℂ)) (t : ℂ) :=
        (hP_ana (t : ℂ) (hsub (mem_closedBall_self zero_le_one))).contDiffAt.of_le le_top
      exact iteratedDeriv_sub h1 h2
    rw [hiter_sub] at hcauchy
    have hre_sub : (iteratedDeriv m (poissonCenteredKKTC (opt n)) (t : ℂ)).re -
        (iteratedDeriv m (fun z => awgnDivC P z - (awgnCap P : ℂ)) (t : ℂ)).re =
        (iteratedDeriv m (poissonCenteredKKTC (opt n)) (t : ℂ) -
          iteratedDeriv m (fun z => awgnDivC P z - (awgnCap P : ℂ)) (t : ℂ)).re := rfl
    rw [hre_sub]
    exact (Complex.abs_re_le_norm _).trans hcauchy

/-! ## 5. First-Principles AWGN KKT Uniqueness, Weak Convergence & Theorem 5 (Part 1) Complete -/

/-- **AWGN KKT Uniqueness (First-Principles, via Symmetrized KL + Bilateral Laplace Uniqueness):**
    Any two probability measures `P₁, P₂` supported on `[-a₀, a₀]` that satisfy the AWGN KKT
    inequality `awgnKKTGap Pᵢ t ≤ 0` on `[-a₀, a₀]` are equal: `P₁ = P₂`. -/
theorem awgn_kkt_uniqueness {a₀ : ℝ} (ha₀ : 0 ≤ a₀)
    {P₁ P₂ : ProbabilityMeasure ℝ}
    (hP1_supp : (P₁ : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP2_supp : (P₂ : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hkkt1 : ∀ t ∈ Icc (-a₀) a₀, awgnKKTGap P₁ t ≤ 0)
    (hkkt2 : ∀ t ∈ Icc (-a₀) a₀, awgnKKTGap P₂ t ≤ 0) :
    P₁ = P₂ := by
  obtain ⟨_, hM1_pos, hM1_cont, hM1_log⟩ := awgnM_props ha₀ hP1_supp
  obtain ⟨_, hM2_pos, hM2_cont, hM2_log⟩ := awgnM_props ha₀ hP2_supp
  -- Output densities `qᵢ v := gaussPdf v * awgnM Pᵢ v = ∫ t, gaussPdf (v - t) ∂Pᵢ`:
  let q : ProbabilityMeasure ℝ → ℝ → ℝ := fun P v => gaussPdf v * awgnM P v
  have hq_eq : ∀ (P : ProbabilityMeasure ℝ), (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 →
      ∀ v : ℝ, q P v = ∫ t : ℝ, gaussPdf (v - t) ∂(P : Measure ℝ) := by
    intro P hPs v
    dsimp [q, awgnM]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only; unfold gaussPdf; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hq1_pos : ∀ v, 0 < q P₁ v := fun v => mul_pos (gaussPdf_pos v) (hM1_pos v)
  have hq2_pos : ∀ v, 0 < q P₂ v := fun v => mul_pos (gaussPdf_pos v) (hM2_pos v)
  have hq1_cont : Continuous (q P₁) := (by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul hM1_cont
  have hq2_cont : Continuous (q P₂) := (by unfold gaussPdf; fun_prop : Continuous gaussPdf).mul hM2_cont
  -- Integrability of `awgnDiv Pⱼ` against `Pᵢ`:
  have hdiv_int : ∀ (P Q : ProbabilityMeasure ℝ),
      (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 → (Q : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 →
      Integrable (awgnDiv Q) (P : Measure ℝ) := by
    intro P Q hPs hQs
    have hcont : Continuous (awgnDiv Q) := by
      have ⟨hd, hr⟩ := awgnDivC_differentiable_and_real ha₀ hQs
      have : awgnDiv Q = fun t : ℝ => (awgnDivC Q (t : ℂ)).re := by ext t; rw [hr t, Complex.ofReal_re]
      rw [this]; exact Complex.continuous_re.comp (hd.continuous.comp Complex.continuous_ofReal)
    obtain ⟨M, hM⟩ := isCompact_Icc (a := -a₀) (b := a₀) |>.exists_bound_of_continuousOn hcont.continuousOn
    refine Integrable.of_bound hcont.aestronglyMeasurable M ?_
    have hae : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-a₀) a₀ := by rw [ae_iff]; convert hPs using 2
    filter_upwards [hae] with t ht
    exact hM t ht
  -- Fubini identity: `∫ t, (awgnDiv P₂ t - awgnDiv P₁ t) ∂P₁ = ∫ v, q P₁ v * log (q P₁ v / q P₂ v)`:
  have hfub : ∀ (P Q : ProbabilityMeasure ℝ),
      (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 → (Q : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 →
      Integrable (fun v : ℝ => q P v * Real.log (q P v / q Q v)) volume ∧
      ∫ t : ℝ, (awgnDiv Q t - awgnDiv P t) ∂(P : Measure ℝ) =
        ∫ v : ℝ, q P v * Real.log (q P v / q Q v) := by
    intro P Q hPs hQs
    obtain ⟨_, hMP_pos, hMP_cont, hMP_log⟩ := awgnM_props ha₀ hPs
    obtain ⟨_, hMQ_pos, hMQ_cont, hMQ_log⟩ := awgnM_props ha₀ hQs
    have hlog_bd : ∀ v : ℝ, |Real.log (awgnM P v / awgnM Q v)| ≤ 2 * a₀ * |v| + a₀ ^ 2 := by
      intro v
      rw [Real.log_div (hMP_pos v).ne' (hMQ_pos v).ne']
      exact (abs_sub _ _).trans (by linarith [hMP_log v, hMQ_log v])
    have hrat_eq : ∀ v : ℝ, q P v / q Q v = awgnM P v / awgnM Q v := fun v => by
      dsimp [q]; exact mul_div_mul_left _ _ (gaussPdf_pos v).ne'
    -- Joint integrability of `(t, v) ↦ gaussPdf (v - t) * log (awgnM P v / awgnM Q v)` on `P × volume`:
    let F : ℝ × ℝ → ℝ := fun p => gaussPdf (p.2 - p.1) * Real.log (awgnM P p.2 / awgnM Q p.2)
    have hF_meas : AEStronglyMeasurable F ((P : Measure ℝ).prod volume) := by
      have hcont : Continuous F := by
        dsimp [F]
        refine ((by unfold gaussPdf; fun_prop : Continuous gaussPdf).comp (continuous_snd.sub continuous_fst)).mul ?_
        exact ((hMP_cont.comp continuous_snd).div (hMQ_cont.comp continuous_snd)
          (fun p => (hMQ_pos p.2).ne')).log (fun p => (div_pos (hMP_pos p.2) (hMQ_pos p.2)).ne')
      exact hcont.aestronglyMeasurable
    have hF_int : Integrable F ((P : Measure ℝ).prod volume) := by
      rw [MeasureTheory.integrable_prod_iff hF_meas]
      have hae : ∀ᵐ t ∂(P : Measure ℝ), t ∈ Icc (-a₀) a₀ := by rw [ae_iff]; convert hPs using 2
      have hslice_int : ∀ t ∈ Icc (-a₀) a₀, Integrable (fun v : ℝ => F (t, v)) volume := by
        intro t ht
        have h1 : Integrable (fun v : ℝ => gaussPdf (v - t) * (2 * a₀ * |v| + a₀ ^ 2)) volume :=
          integrable_gaussPdf_mul_quad (f := fun v => 2 * a₀ * |v| + a₀ ^ 2) t
            (2 * a₀ + a₀ ^ 2 + 1) (by positivity) (by fun_prop : Continuous fun v : ℝ => 2 * a₀ * |v| + a₀ ^ 2).measurable
            (fun v => by
              rw [abs_of_nonneg (by positivity)]
              nlinarith [sq_nonneg (|v| - 1), sq_abs v, abs_nonneg v, ha₀, sq_nonneg a₀])
        refine h1.mono' ((by unfold gaussPdf; fun_prop : Continuous fun v => gaussPdf (v - t)).mul
          ((hMP_cont.div hMQ_cont fun v => (hMQ_pos v).ne').log
            fun v => (div_pos (hMP_pos v) (hMQ_pos v)).ne')).aestronglyMeasurable
          (Eventually.of_forall fun v => ?_)
        dsimp only [F]
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos _)]
        exact mul_le_mul_of_nonneg_left (hlog_bd v) (gaussPdf_pos _).le
      refine ⟨hae.mono fun t ht => hslice_int t ht, ?_⟩
      -- Uniform bound on `∫ v, ‖F (t, v)‖` for `t ∈ [-a₀, a₀]`:
      have hdom' : ∀ t ∈ Icc (-a₀) a₀, ∫ v : ℝ, ‖F (t, v)‖ ≤ 2 * a₀ * (a₀ + 2) + a₀ ^ 2 := by
        intro t ht
        have ht_abs : |t| ≤ a₀ := abs_le.mpr ht
        have h1 : Integrable (fun v : ℝ => gaussPdf (v - t) * (2 * a₀ * (|v - t| + a₀) + a₀ ^ 2)) volume :=
          integrable_gaussPdf_mul_quad (f := fun v => 2 * a₀ * (|v - t| + a₀) + a₀ ^ 2) t
            (2 * a₀ * (2 * a₀ + 1) + a₀ ^ 2 + 2 * a₀ + 1) (by positivity)
            (by fun_prop : Continuous fun v : ℝ => 2 * a₀ * (|v - t| + a₀) + a₀ ^ 2).measurable
            (fun v => by
              rw [abs_of_nonneg (by positivity)]
              have htri : |v - t| ≤ |v| + a₀ := by have := abs_sub v t; linarith
              have hv1 : |v| ≤ 1 + v ^ 2 := by nlinarith [sq_nonneg (|v| - 1), sq_abs v]
              have hstep1 : 2 * a₀ * (|v - t| + a₀) + a₀ ^ 2 ≤ 2 * a₀ * (|v| + 2 * a₀) + a₀ ^ 2 := by nlinarith [htri, ha₀]
              have hstep2 : 2 * a₀ * |v| ≤ 2 * a₀ * (1 + v ^ 2) := mul_le_mul_of_nonneg_left hv1 (by positivity)
              have hstep3 : 2 * a₀ * (2 * a₀) + a₀ ^ 2 ≤ (2 * a₀ * (2 * a₀ + 1) + a₀ ^ 2 + 1) * (1 + v ^ 2) := by
                nlinarith [sq_nonneg v, sq_nonneg a₀, ha₀]
              linarith [hstep1, hstep2, hstep3])
        calc ∫ v : ℝ, ‖F (t, v)‖
            ≤ ∫ v : ℝ, gaussPdf (v - t) * (2 * a₀ * (|v - t| + a₀) + a₀ ^ 2) := by
              refine integral_mono (hslice_int t ht).norm h1 fun v => ?_
              dsimp only [F]; rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussPdf_pos _)]
              have hv : |v| ≤ |v - t| + a₀ := by
                have h1' : |v| = |(v - t) + t| := by ring_nf
                rw [h1']; exact (abs_add_le _ _).trans (by linarith)
              exact mul_le_mul_of_nonneg_left ((hlog_bd v).trans (by nlinarith)) (gaussPdf_pos _).le
          _ = ∫ u : ℝ, gaussPdf u * (2 * a₀ * (|u| + a₀) + a₀ ^ 2) :=
              MeasureTheory.integral_sub_right_eq_self (fun u => gaussPdf u * (2 * a₀ * (|u| + a₀) + a₀ ^ 2)) t
          _ ≤ ∫ u : ℝ, gaussPdf u * (2 * a₀ * (1 + u ^ 2 / 2 + a₀) + a₀ ^ 2) := by
              have h2 : Integrable (fun u : ℝ => gaussPdf u * (2 * a₀ * (1 + u ^ 2 / 2 + a₀) + a₀ ^ 2)) volume := by
                have hq := integrable_gaussPdf_mul_quad (f := fun u => 2 * a₀ * (1 + u ^ 2 / 2 + a₀) + a₀ ^ 2) 0
                  (2 * a₀ * (1 + a₀) + a₀ ^ 2 + a₀ + 1) (by positivity)
                  (by fun_prop : Continuous fun u : ℝ => 2 * a₀ * (1 + u ^ 2 / 2 + a₀) + a₀ ^ 2).measurable
                  (fun u => by
                    rw [abs_of_nonneg (by positivity)]
                    have h1' : a₀ * u ^ 2 ≤ (2 * a₀ * (1 + a₀) + a₀ ^ 2 + a₀ + 1) * u ^ 2 :=
                      mul_le_mul_of_nonneg_right (by nlinarith [ha₀, sq_nonneg a₀]) (sq_nonneg u)
                    nlinarith [h1', ha₀, sq_nonneg a₀])
                exact hq.congr (Eventually.of_forall fun u => by simp)
              have h1_shift : Integrable (fun u : ℝ => gaussPdf u * (2 * a₀ * (|u| + a₀) + a₀ ^ 2)) volume :=
                (h1.comp_add_right t).congr (Eventually.of_forall fun u => by simp)
              refine integral_mono h1_shift h2 fun u => ?_
              refine mul_le_mul_of_nonneg_left ?_ (gaussPdf_pos _).le
              nlinarith [sq_nonneg (|u| - 1), sq_abs u, ha₀]
          _ = (2 * a₀ * (1 + a₀) + a₀ ^ 2) + a₀ := by
              have hsplit : (fun u : ℝ => gaussPdf u * (2 * a₀ * (1 + u ^ 2 / 2 + a₀) + a₀ ^ 2)) =
                  fun u => (2 * a₀ * (1 + a₀) + a₀ ^ 2) * gaussPdf u + a₀ * (u ^ 2 * gaussPdf u) := by
                ext u; ring
              have hg_int : Integrable gaussPdf volume := by
                simpa using integrable_gaussPdf_shift 0
              have hg2_int : Integrable (fun u : ℝ => u ^ 2 * gaussPdf u) volume := by
                have hq := integrable_gaussPdf_mul_quad (f := fun u => u ^ 2) 0 1 zero_le_one
                  (by fun_prop : Continuous fun u : ℝ => u ^ 2).measurable
                  (fun u => by rw [abs_of_nonneg (sq_nonneg u)]; nlinarith)
                exact hq.congr (Eventually.of_forall fun u => by simp [mul_comm])
              rw [hsplit, integral_add (hg_int.const_mul _) (hg2_int.const_mul a₀),
                integral_const_mul, integral_const_mul, integral_gaussPdf_eq_one,
                integral_sq_mul_gaussPdf_eq_one]
              ring
          _ ≤ 2 * a₀ * (a₀ + 2) + a₀ ^ 2 := by nlinarith [ha₀]
      refine Integrable.of_bound hF_meas.norm.integral_prod_right' (2 * a₀ * (a₀ + 2) + a₀ ^ 2) ?_
      filter_upwards [hae] with t ht
      rw [Real.norm_of_nonneg (integral_nonneg fun v => norm_nonneg _)]
      exact hdom' t ht
    -- Apply Fubini (`integral_integral_swap`):
    have hswap := MeasureTheory.integral_integral_swap (f := fun t v => F (t, v)) hF_int
    have hRHS_eq : (fun v : ℝ => ∫ t : ℝ, F (t, v) ∂(P : Measure ℝ)) =
        fun v => q P v * Real.log (q P v / q Q v) := by
      ext v; dsimp [F]
      rw [integral_mul_const, ← hq_eq P hPs v, ← hrat_eq v]
    have hLHS_eq : ∀ t : ℝ, awgnDiv Q t - awgnDiv P t = ∫ v : ℝ, F (t, v) := by
      intro t
      unfold awgnDiv; dsimp [F]
      have h1 : Integrable (fun v => gaussPdf (v - t) * Real.log (awgnM Q v)) volume := by
        have hq := integrable_gaussPdf_mul_quad (f := fun v => Real.log (awgnM Q v)) t
          (a₀ + a₀ ^ 2 / 2 + 1) (by positivity)
          (hMQ_cont.log fun v => (hMQ_pos v).ne').measurable
          (fun v => (hMQ_log v).trans (by nlinarith [sq_nonneg (|v| - 1), sq_abs v, ha₀]))
        exact hq
      have h2 : Integrable (fun v => gaussPdf (v - t) * Real.log (awgnM P v)) volume := by
        have hq := integrable_gaussPdf_mul_quad (f := fun v => Real.log (awgnM P v)) t
          (a₀ + a₀ ^ 2 / 2 + 1) (by positivity)
          (hMP_cont.log fun v => (hMP_pos v).ne').measurable
          (fun v => (hMP_log v).trans (by nlinarith [sq_nonneg (|v| - 1), sq_abs v, ha₀]))
        exact hq
      have hsub : (t ^ 2 / 2 - ∫ v, gaussPdf (v - t) * Real.log (awgnM Q v)) -
          (t ^ 2 / 2 - ∫ v, gaussPdf (v - t) * Real.log (awgnM P v)) =
          ∫ v, (gaussPdf (v - t) * Real.log (awgnM P v) - gaussPdf (v - t) * Real.log (awgnM Q v)) := by
        rw [integral_sub h2 h1]; ring
      rw [hsub]; refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      dsimp only [F]; rw [Real.log_div (hMP_pos v).ne' (hMQ_pos v).ne']; ring
    refine ⟨?_, ?_⟩
    · rw [← hRHS_eq]; exact hF_int.integral_prod_right
    · simp_rw [hLHS_eq]; rw [hswap, hRHS_eq]
  -- Now integrate `awgnKKTGap P₂ ≤ 0` against `P₁` and `awgnKKTGap P₁ ≤ 0` against `P₂` and add!
  have ⟨hint12, hfub12⟩ := hfub P₁ P₂ hP1_supp hP2_supp
  have ⟨hint21, hfub21⟩ := hfub P₂ P₁ hP2_supp hP1_supp
  have hle12 : ∫ t : ℝ, awgnDiv P₂ t ∂(P₁ : Measure ℝ) ≤ awgnCap P₂ := by
    have h0 : ∫ t : ℝ, awgnKKTGap P₂ t ∂(P₁ : Measure ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      have hae : ∀ᵐ t ∂(P₁ : Measure ℝ), t ∈ Icc (-a₀) a₀ := by rw [ae_iff]; convert hP1_supp using 2
      exact hae.mono fun t ht => hkkt2 t ht
    have hsub : ∫ t : ℝ, awgnKKTGap P₂ t ∂(P₁ : Measure ℝ) =
        (∫ t : ℝ, awgnDiv P₂ t ∂(P₁ : Measure ℝ)) - awgnCap P₂ := by
      unfold awgnKKTGap
      rw [integral_sub (hdiv_int P₁ P₂ hP1_supp hP2_supp) (integrable_const _), integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hle21 : ∫ t : ℝ, awgnDiv P₁ t ∂(P₂ : Measure ℝ) ≤ awgnCap P₁ := by
    have h0 : ∫ t : ℝ, awgnKKTGap P₁ t ∂(P₂ : Measure ℝ) ≤ 0 := by
      refine integral_nonpos_of_ae ?_
      have hae : ∀ᵐ t ∂(P₂ : Measure ℝ), t ∈ Icc (-a₀) a₀ := by rw [ae_iff]; convert hP2_supp using 2
      exact hae.mono fun t ht => hkkt1 t ht
    have hsub : ∫ t : ℝ, awgnKKTGap P₁ t ∂(P₂ : Measure ℝ) =
        (∫ t : ℝ, awgnDiv P₁ t ∂(P₂ : Measure ℝ)) - awgnCap P₁ := by
      unfold awgnKKTGap
      rw [integral_sub (hdiv_int P₂ P₁ hP2_supp hP1_supp) (integrable_const _), integral_const,
        Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul]
    linarith
  have hsym_nonpos : ∫ v : ℝ, (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v) ≤ 0 := by
    have hsum_eq : (∫ v : ℝ, q P₁ v * Real.log (q P₁ v / q P₂ v)) +
        (∫ v : ℝ, q P₂ v * Real.log (q P₂ v / q P₁ v)) =
        ∫ v : ℝ, (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v) := by
      rw [← integral_add hint12 hint21]
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hlog_inv : Real.log (q P₂ v / q P₁ v) = -Real.log (q P₁ v / q P₂ v) := by
        rw [Real.log_div (hq2_pos v).ne' (hq1_pos v).ne', Real.log_div (hq1_pos v).ne' (hq2_pos v).ne']; ring
      change q P₁ v * Real.log (q P₁ v / q P₂ v) + q P₂ v * Real.log (q P₂ v / q P₁ v) = _
      rw [hlog_inv]; ring
    rw [← hsum_eq, ← hfub12, ← hfub21,
      integral_sub (hdiv_int P₁ P₂ hP1_supp hP2_supp) (hdiv_int P₁ P₁ hP1_supp hP1_supp),
      integral_sub (hdiv_int P₂ P₁ hP2_supp hP1_supp) (hdiv_int P₂ P₂ hP2_supp hP2_supp)]
    unfold awgnCap at hle12 hle21
    linarith
  -- Since `(q₁ - q₂) * log (q₁ / q₂) ≥ 0` and continuous, `q₁ v = q₂ v` for all `v : ℝ`!
  have hsym_nonneg : ∀ v : ℝ, 0 ≤ (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v) := fun v => by
    rcases le_total (q P₂ v) (q P₁ v) with h | h
    · exact mul_nonneg (sub_nonneg.mpr h) (Real.log_nonneg ((one_le_div (hq2_pos v)).mpr h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h)
        (Real.log_nonpos (div_pos (hq1_pos v) (hq2_pos v)).le ((div_le_one (hq2_pos v)).mpr h))
  have hsym_cont : Continuous (fun v : ℝ => (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v)) :=
    (hq1_cont.sub hq2_cont).mul ((hq1_cont.div hq2_cont fun v => (hq2_pos v).ne').log
      fun v => (div_pos (hq1_pos v) (hq2_pos v)).ne')
  have hsym_int : Integrable (fun v : ℝ => (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v)) volume :=
    (hint12.add hint21).congr (Eventually.of_forall fun v => by
      have hlog_inv : Real.log (q P₂ v / q P₁ v) = -Real.log (q P₁ v / q P₂ v) := by
        rw [Real.log_div (hq2_pos v).ne' (hq1_pos v).ne', Real.log_div (hq1_pos v).ne' (hq2_pos v).ne']; ring
      change q P₁ v * Real.log (q P₁ v / q P₂ v) + q P₂ v * Real.log (q P₂ v / q P₁ v) = _
      rw [hlog_inv]; ring)
  have hsym_zero : ∀ v : ℝ, (q P₁ v - q P₂ v) * Real.log (q P₁ v / q P₂ v) = 0 := by
    have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg hsym_nonneg hsym_int).mp
      (le_antisymm hsym_nonpos (integral_nonneg hsym_nonneg))
    exact fun v => congrFun ((Continuous.ae_eq_iff_eq volume hsym_cont continuous_const).mp hae0) v
  have hM_eq : ∀ v : ℝ, awgnM P₁ v = awgnM P₂ v := by
    intro v
    have h0 := hsym_zero v
    have hq_eq_v : q P₁ v = q P₂ v := by
      rcases mul_eq_zero.mp h0 with h1 | h2
      · linarith
      · have h3 : q P₁ v / q P₂ v = 1 := by
          have := Real.log_eq_zero.mp h2
          rcases this with h | h | h
          · exact absurd h (div_pos (hq1_pos v) (hq2_pos v)).ne'
          · exact h
          · linarith [div_pos (hq1_pos v) (hq2_pos v)]
        exact (div_eq_one_iff_eq (hq2_pos v).ne').mp h3
    dsimp [q] at hq_eq_v
    exact mul_left_cancel₀ (gaussPdf_pos v).ne' hq_eq_v
  -- Apply `bilateral_laplace_uniqueness` to `νᵢ := Pᵢ.withDensity (fun s => ofReal (exp (-s^2/2)))`!
  let w_dens : ℝ → ENNReal := fun s => ENNReal.ofReal (Real.exp (-(s ^ 2) / 2))
  have hw_meas : Measurable w_dens := (by fun_prop : Continuous fun s : ℝ => Real.exp (-(s ^ 2) / 2)).measurable.ennreal_ofReal
  let ν₁ : Measure ℝ := (P₁ : Measure ℝ).withDensity w_dens
  let ν₂ : Measure ℝ := (P₂ : Measure ℝ).withDensity w_dens
  have hfin : ∀ (P : ProbabilityMeasure ℝ), IsFiniteMeasure ((P : Measure ℝ).withDensity w_dens) := by
    intro P; refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ s, w_dens s ∂(P : Measure ℝ)
        ≤ ∫⁻ _s, (1 : ENNReal) ∂(P : Measure ℝ) :=
          lintegral_mono fun s => ENNReal.ofReal_le_one.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s]))
      _ = 1 := by simp
      _ < ⊤ := ENNReal.one_lt_top
  haveI : IsFiniteMeasure ν₁ := hfin P₁
  haveI : IsFiniteMeasure ν₂ := hfin P₂
  have hexp_mom : ∀ (P : ProbabilityMeasure ℝ), (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 →
      ∀ M : ℝ, 0 < M → Integrable (fun s : ℝ => Real.exp (M * |s|)) ((P : Measure ℝ).withDensity w_dens) := by
    intro P hPs M _
    haveI := hfin P
    refine Integrable.of_bound (by fun_prop : Continuous _).aestronglyMeasurable (Real.exp (M * a₀)) ?_
    have hae : ∀ᵐ s ∂((P : Measure ℝ).withDensity w_dens), s ∈ Icc (-a₀) a₀ := by
      rw [ae_iff]
      have h0 : ((P : Measure ℝ).withDensity w_dens) (Icc (-a₀) a₀)ᶜ = 0 := by
        rw [withDensity_apply _ measurableSet_Icc.compl]
        exact setLIntegral_measure_zero _ _ hPs
      convert h0 using 2
    filter_upwards [hae] with s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hs) (by positivity))
  have hlap : ∀ t : ℝ, ∫ s : ℝ, Real.exp (t * s) ∂ν₁ = ∫ s : ℝ, Real.exp (t * s) ∂ν₂ := by
    intro t
    have hwd : ∀ (P : ProbabilityMeasure ℝ),
        ∫ s : ℝ, Real.exp (t * s) ∂((P : Measure ℝ).withDensity w_dens) = awgnM P t := by
      intro P
      rw [integral_withDensity_eq_integral_toReal_smul hw_meas
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      unfold awgnM
      refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [w_dens, ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
      exact (Real.exp_add _ _).symm.trans (by congr 1; ring)
    rw [hwd P₁, hwd P₂, hM_eq t]
  have hν_eq : ν₁ = ν₂ := bilateral_laplace_uniqueness (hexp_mom P₁ hP1_supp) (hexp_mom P₂ hP2_supp) hlap
  -- Recover `P₁ = P₂` by canceling the strictly positive density `w_dens`!
  have hmeas_eq : (P₁ : Measure ℝ) = (P₂ : Measure ℝ) := by
    ext s hs
    have hrecover : ∀ (P : ProbabilityMeasure ℝ),
        (P : Measure ℝ) s = ∫⁻ x in s, ENNReal.ofReal (Real.exp (x ^ 2 / 2)) ∂((P : Measure ℝ).withDensity w_dens) := by
      intro P
      symm
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ hw_meas
        (by fun_prop : Continuous fun x : ℝ => Real.exp (x ^ 2 / 2)).measurable.ennreal_ofReal hs]
      have h1 : ∀ x : ℝ, w_dens x * ENNReal.ofReal (Real.exp (x ^ 2 / 2)) = 1 := fun x => by
        dsimp [w_dens]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, show -(x ^ 2) / 2 + x ^ 2 / 2 = 0 by ring,
          Real.exp_zero, ENNReal.ofReal_one]
      have h2 : ∫⁻ x in s, (w_dens * fun x => ENNReal.ofReal (Real.exp (x ^ 2 / 2))) x ∂(P : Measure ℝ) =
          ∫⁻ _x in s, (1 : ENNReal) ∂(P : Measure ℝ) := lintegral_congr h1
      rw [h2, setLIntegral_one]
    rw [hrecover P₁, hrecover P₂]
    change ∫⁻ x in s, ENNReal.ofReal (Real.exp (x ^ 2 / 2)) ∂ν₁ =
      ∫⁻ x in s, ENNReal.ofReal (Real.exp (x ^ 2 / 2)) ∂ν₂
    rw [hν_eq]
  exact ProbabilityMeasure.toMeasure_injective hmeas_eq

/-- **Weak Convergence of Centered Poisson Optimizers to the Unique AWGN Optimizer:**
    For any `a₀ > 0`, `b_n → ∞`, `a_n → a₀`, `opt n : ShamaiOptimizer ((b n)^2) (2 * a n * b n + (a n)^2)`,
    and AWGN KKT optimizer `P` supported on `[-a₀, a₀]` (`awgnKKTGap P ≤ 0` on `[-a₀, a₀]`),
    the centered empirical priors `centeredPrior (opt n)` converge weakly to `P`. -/
theorem centeredPrior_tendsto_awgn {a₀ : ℝ} (ha₀ : 0 < a₀)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_kkt : ∀ t ∈ Icc (-a₀) a₀, awgnKKTGap P t ≤ 0) :
    Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P) := by
  -- Proof by Urysohn subsequence principle + Prokhorov compactness + `awgn_kkt_uniqueness`!
  by_contra hnot
  rw [_root_.tendsto_nhds] at hnot
  push_neg at hnot
  obtain ⟨U, hU_open, hP_U, hfreq⟩ := hnot
  -- Extract a strictly increasing subsequence `φ : ℕ → ℕ` with `centeredPrior (opt (φ k)) ∉ U` and `a (φ k) ≤ a₀ + 1`:
  have ha_ev : ∀ᶠ n in atTop, a n ≤ a₀ + 1 := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) 1 zero_lt_one
    filter_upwards [eventually_ge_atTop N] with n hn
    linarith [(abs_lt.mp (Real.dist_eq (a n) a₀ ▸ hN n hn)).2]
  have hfreq' : ∃ᶠ n in atTop, centeredPrior (opt n) ∉ U ∧ a n ≤ a₀ + 1 := by
    rw [Filter.frequently_atTop]
    rw [Filter.eventually_atTop] at ha_ev
    obtain ⟨N₁, hN₁⟩ := ha_ev
    intro N
    have hnot_mem : ¬ (∀ᶠ n in atTop, centeredPrior (opt n) ∈ U) := hfreq
    rw [Filter.eventually_atTop] at hnot_mem; push_neg at hnot_mem
    obtain ⟨n, hn, hnU⟩ := hnot_mem (max N N₁)
    exact ⟨n, (le_max_left _ _).trans hn, hnU, hN₁ n ((le_max_right _ _).trans hn)⟩
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq'
  -- The set `S := range (fun k => (centeredPrior (opt (φ k)) : Measure ℝ))` is tight on `Icc (-(a₀ + 1)) (a₀ + 1)`!
  have htight : IsTightMeasureSet (Set.range fun k => (centeredPrior (opt (φ k)) : Measure ℝ)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε _
    refine ⟨Icc (-(a₀ + 1)) (a₀ + 1), isCompact_Icc, ?_⟩
    rintro _ ⟨k, rfl⟩
    have h0 : (centeredPrior (opt (φ k)) : Measure ℝ) (Icc (-(a₀ + 1)) (a₀ + 1))ᶜ = 0 := by
      unfold centeredPrior
      have hind : ∀ s_set : Finset (Fin (opt (φ k)).k),
          (∑ i ∈ s_set, ENNReal.ofReal ((opt (φ k)).w.pmf i) •
            Measure.dirac (intensityToCentered (b (φ k)) (a (φ k)) ((opt (φ k)).pts i)))
            (Icc (-(a₀ + 1)) (a₀ + 1))ᶜ = 0 := by
        intro s_set
        induction s_set using Finset.induction_on with
        | empty => simp
        | @insert i s_set hi ih =>
          rw [Finset.sum_insert hi, Measure.coe_add, Pi.add_apply, ih, add_zero,
            Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ measurableSet_Icc.compl]
          have hmem := intensityToCentered_mem (hb_pos (φ k)).le (ha_pos (φ k))
            ((opt (φ k)).pts_mem i).1 ((opt (φ k)).pts_mem i).2
          have hnot_c : intensityToCentered (b (φ k)) (a (φ k)) ((opt (φ k)).pts i) ∉ (Icc (-(a₀ + 1)) (a₀ + 1))ᶜ := by
            simp only [mem_compl_iff, mem_Icc, not_not]
            exact ⟨by linarith [hmem.1, (hφ_prop k).2], by linarith [hmem.2, (hφ_prop k).2]⟩
          rw [Set.indicator_of_notMem hnot_c, mul_zero]
      exact hind Finset.univ
    change (centeredPrior (opt (φ k)) : Measure ℝ) (Icc (-(a₀ + 1)) (a₀ + 1))ᶜ ≤ ε
    rw [h0]; exact bot_le
  have hcomp : IsCompact (closure (Set.range fun k => centeredPrior (opt (φ k)))) :=
    isCompact_closure_of_isTightMeasureSet (S := Set.range fun k => centeredPrior (opt (φ k)))
      (by
        convert htight using 1
        ext μ; simp [Set.mem_image, Set.mem_range])
  -- Extract a convergent subsequence `ψ : ℕ → ℕ` with limit `Q : ProbabilityMeasure ℝ`:
  obtain ⟨Q, _, ψ, hψ_mono, hψ_tend⟩ := hcomp.isSeqCompact (fun k => subset_closure ⟨k, rfl⟩)
  -- Show `(Q : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0`:
  have hQ_supp : (Q : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0 := by
    have hdelta : ∀ δ : ℝ, 0 < δ → (Q : Measure ℝ) (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ = 0 := by
      intro δ hδ
      let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
        ⟨fun t => min 1 (max 0 ((|t| - (a₀ + δ)) / δ)), by fun_prop⟩ 1
        (fun x y => by
          dsimp only [ContinuousMap.coe_mk]
          have h01 : ∀ t : ℝ, 0 ≤ min 1 (max 0 ((|t| - (a₀ + δ)) / δ)) ∧
              min 1 (max 0 ((|t| - (a₀ + δ)) / δ)) ≤ 1 := fun t => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
          rw [Real.dist_eq, abs_le]; constructor <;> linarith [(h01 x).1, (h01 x).2, (h01 y).1, (h01 y).2])
      have hg_tend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hψ_tend) g
      have ha_sub : Tendsto (fun m => a (φ (ψ m))) atTop (nhds a₀) :=
        ha_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
      have hg_ev0 : ∀ᶠ m in atTop, ∫ t, g t ∂(centeredPrior (opt (φ (ψ m))) : Measure ℝ) = 0 := by
        obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp ha_sub) δ hδ
        filter_upwards [eventually_ge_atTop M₀] with m hm
        have ha_le : a (φ (ψ m)) ≤ a₀ + δ := by linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hM₀ m hm)).2]
        unfold centeredPrior
        have hind : ∀ s_set : Finset (Fin (opt (φ (ψ m))).k),
            ∫ t, g t ∂(∑ i ∈ s_set, ENNReal.ofReal ((opt (φ (ψ m))).w.pmf i) •
              Measure.dirac (intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts i))) = 0 := by
          intro s_set
          induction s_set using Finset.induction_on with
          | empty => simp
          | @insert i s_set hi ih =>
            rw [Finset.sum_insert hi]
            have hint_i : Integrable (fun t => g t)
                (ENNReal.ofReal ((opt (φ (ψ m))).w.pmf i) •
                  Measure.dirac (intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts i))) :=
              Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne
            have hint_s : Integrable (fun t => g t)
                (∑ j ∈ s_set, ENNReal.ofReal ((opt (φ (ψ m))).w.pmf j) •
                  Measure.dirac (intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts j))) := by
              clear ih hi
              induction s_set using Finset.induction_on with
              | empty => simp [integrable_zero_measure]
              | @insert j t hj iht =>
                rw [Finset.sum_insert hj]
                exact Integrable.add_measure
                  (Integrable.smul_measure (integrable_dirac (by simp)) ENNReal.ofReal_lt_top.ne) iht
            rw [integral_add_measure hint_i hint_s, ih, add_zero, integral_smul_measure, integral_dirac, smul_eq_mul]
            have hmem := intensityToCentered_mem (hb_pos (φ (ψ m))).le (ha_pos (φ (ψ m)))
              ((opt (φ (ψ m))).pts_mem i).1 ((opt (φ (ψ m))).pts_mem i).2
            have habs : |intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts i)| ≤ a₀ + δ :=
              (abs_le.mpr hmem).trans ha_le
            have hg0 : g (intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts i)) = 0 := by
              set x := intensityToCentered (b (φ (ψ m))) (a (φ (ψ m))) ((opt (φ (ψ m))).pts i)
              change min 1 (max 0 ((|x| - (a₀ + δ)) / δ)) = 0
              have hx0 : (|x| - (a₀ + δ)) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
              rw [max_eq_left hx0, min_eq_right zero_le_one]
            rw [hg0, mul_zero]
        exact hind Finset.univ
      have hQ_int0 : ∫ t, g t ∂(Q : Measure ℝ) = 0 :=
        tendsto_nhds_unique hg_tend (tendsto_const_nhds.congr' (hg_ev0.mono fun _ h => h.symm))
      have hg_nonneg : ∀ t : ℝ, 0 ≤ g t := fun t => le_min zero_le_one (le_max_left _ _)
      have hge_ind : ∀ t ∈ (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ, (1 : ℝ) ≤ g t := by
        intro t ht
        simp only [mem_compl_iff, mem_Icc, not_and_or, not_le] at ht
        have habs : a₀ + 2 * δ < |t| := by
          rcases ht with h1 | h2
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
          · exact lt_of_lt_of_le h2 (le_abs_self t)
        change 1 ≤ min 1 (max 0 ((|t| - (a₀ + δ)) / δ))
        have h1 : 1 ≤ (|t| - (a₀ + δ)) / δ := by rw [one_le_div hδ]; linarith
        rw [max_eq_right (by linarith), min_eq_left h1]
      have hset0 : ((Q : Measure ℝ) (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ).toReal ≤ 0 := by
        calc ((Q : Measure ℝ) (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ).toReal
            = ∫ _t in (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ, (1 : ℝ) ∂(Q : Measure ℝ) := by
              rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
          _ ≤ ∫ t in (Icc (-(a₀ + 2 * δ)) (a₀ + 2 * δ))ᶜ, g t ∂(Q : Measure ℝ) :=
              setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
                (g.integrable (Q : Measure ℝ)).integrableOn measurableSet_Icc.compl hge_ind
          _ ≤ ∫ t, g t ∂(Q : Measure ℝ) :=
              setIntegral_le_integral (g.integrable (Q : Measure ℝ)) (Eventually.of_forall hg_nonneg)
          _ = 0 := hQ_int0
      exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hset0 ENNReal.toReal_nonneg)
        |>.resolve_right (measure_ne_top _ _)
    have hunion : (Icc (-a₀) a₀)ᶜ = ⋃ k : ℕ, (Icc (-(a₀ + 2 * (1 / ((k : ℝ) + 1)))) (a₀ + 2 * (1 / ((k : ℝ) + 1))))ᶜ := by
      ext t; simp only [mem_compl_iff, mem_Icc, mem_iUnion]
      constructor
      · intro ht
        rw [not_and_or] at ht; push_neg at ht
        have hpos : 0 < |t| - a₀ := by
          rcases ht with h1 | h2
          · linarith [neg_le_abs t]
          · linarith [le_abs_self t]
        obtain ⟨k, hk⟩ := exists_nat_gt (2 / (|t| - a₀))
        refine ⟨k, ?_⟩
        have hlt : 2 * (1 / ((k : ℝ) + 1)) < |t| - a₀ := by
          rw [mul_one_div, div_lt_iff₀ (by positivity)]
          have h1 := (div_lt_iff₀ hpos).mp hk
          nlinarith
        intro ⟨h1, h2⟩
        have : |t| ≤ a₀ + 2 * (1 / ((k : ℝ) + 1)) := abs_le.mpr ⟨h1, h2⟩
        linarith
      · rintro ⟨k, hk⟩ ⟨h1, h2⟩
        exact hk ⟨by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity],
          by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]⟩
    rw [hunion]
    exact measure_iUnion_null fun k => hdelta (1 / ((k : ℝ) + 1)) (by positivity)
  -- Show `∀ t ∈ Icc (-a₀) a₀, awgnKKTGap Q t ≤ 0` via `poissonCenteredKKTC_tendsto_uniform`:
  have hQ_kkt : ∀ t ∈ Icc (-a₀) a₀, awgnKKTGap Q t ≤ 0 := by
    have hsub_b : Tendsto (fun m => b (φ (ψ m))) atTop atTop :=
      hb_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hsub_a : Tendsto (fun m => a (φ (ψ m))) atTop (nhds a₀) :=
      ha_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)
    have hunif := poissonCenteredKKTC_tendsto_uniform (R := a₀ + 2) ha₀ (by linarith)
      (fun m => hb_pos (φ (ψ m))) (fun m => ha_pos (φ (ψ m))) hsub_b hsub_a
      (fun m => opt (φ (ψ m))) hQ_supp hψ_tend
    have hQ_int : ∀ t ∈ Ioo (-a₀) a₀, awgnKKTGap Q t ≤ 0 := by
      intro t ht
      have ht_ball : (t : ℂ) ∈ closedBall (0 : ℂ) (a₀ + 2) := by
        rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
        linarith [abs_le.mpr ⟨ht.1.le, ht.2.le⟩]
      have hptC : Tendsto (fun m => poissonCenteredKKTC (opt (φ (ψ m))) (t : ℂ)) atTop
          (nhds (awgnDivC Q (t : ℂ) - (awgnCap Q : ℂ))) :=
        hunif.tendsto_at ht_ball
      have hptR : Tendsto (fun m => (poissonCenteredKKTC (opt (φ (ψ m))) (t : ℂ)).re) atTop
          (nhds (awgnKKTGap Q t)) := by
        have h1 := (Complex.continuous_re.tendsto _).comp hptC
        have hr := (awgnDivC_differentiable_and_real ha₀.le hQ_supp).2 t
        simpa [Function.comp_def, awgnKKTGap, hr] using h1
      have hev_le : ∀ᶠ m in atTop, (poissonCenteredKKTC (opt (φ (ψ m))) (t : ℂ)).re ≤ 0 := by
        have hδ : 0 < min (a₀ - t) (t + a₀) := lt_min (by linarith [ht.2]) (by linarith [ht.1])
        obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hsub_a) (min (a₀ - t) (t + a₀)) hδ
        filter_upwards [eventually_ge_atTop M₀] with m hm
        have hdist := abs_lt.mp (Real.dist_eq _ _ ▸ hM₀ m hm)
        have ht1 : -(a (φ (ψ m))) ≤ t := by linarith [hdist.1, min_le_right (a₀ - t) (t + a₀)]
        have ht2 : t ≤ a (φ (ψ m)) := by linarith [hdist.1, min_le_left (a₀ - t) (t + a₀)]
        rw [poissonCenteredKKTC_real_eq (hb_pos (φ (ψ m))) (ha_pos (φ (ψ m))) (opt (φ (ψ m)))
          (by linarith [hb_pos (φ (ψ m)), ht1]), Complex.ofReal_re]
        exact poissonCenteredKKT_le_zero (hb_pos (φ (ψ m))).le (ha_pos (φ (ψ m))) (opt (φ (ψ m))) ht1 ht2
      exact le_of_tendsto hptR hev_le
    -- Extend from `Ioo (-a₀) a₀` to `Icc (-a₀) a₀` by continuity:
    have hQ_cont : Continuous (awgnKKTGap Q) := by
      have ⟨hd, hr⟩ := awgnDivC_differentiable_and_real ha₀.le hQ_supp
      have heq : awgnKKTGap Q = fun t : ℝ => (awgnDivC Q (t : ℂ) - (awgnCap Q : ℂ)).re := by
        ext t; unfold awgnKKTGap; rw [hr t, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp ((hd.continuous.sub continuous_const).comp Complex.continuous_ofReal)
    intro t ht
    have hcl : t ∈ closure (Ioo (-a₀) a₀) := by rw [closure_Ioo (by linarith)]; exact ht
    exact ((isClosed_le hQ_cont continuous_const).closure_subset_iff.mpr (fun s hs => hQ_int s hs)) hcl
  -- Uniqueness forces `Q = P`, contradicting `centeredPrior (opt (φ (ψ m))) ∉ U`!
  have hQP : Q = P := awgn_kkt_uniqueness ha₀.le hQ_supp hP_supp hQ_kkt hP_kkt
  rw [hQP] at hψ_tend
  have hev_U : ∀ᶠ m in atTop, centeredPrior (opt (φ (ψ m))) ∈ U :=
    hψ_tend (hU_open.mem_nhds hP_U)
  obtain ⟨m, hm⟩ := hev_U.exists
  exact (hφ_prop (ψ m)).1 hm

/-- **Theorem 5 (Part 1 — Complete, Discharging All `C^m` Convergence Hypotheses):**
    Let `a₀ > 0`, `b_n → ∞`, `a_n → a₀`, `opt n : ShamaiOptimizer ((b n)^2) (2 * a n * b n + (a n)^2)`,
    and let `P : ProbabilityMeasure ℝ` be the unique AWGN KKT optimizer on `[-a₀, a₀]`.
    Given finitely many contact intervals `U_j = [lo_j, hi_j]` (`j : Fin r`, `m_j ≥ 1`) such that:
    1. `awgnKKTGap P t < 0` for all `t ∈ [-a₀, a₀] \ ⋃_j (lo_j, hi_j)`, and
    2. `iteratedDeriv (m_j) (awgnKKTGap P) t ≠ 0` for all `t ∈ [lo_j, hi_j]`,
    then (with NO external `C^m` or weak-convergence hypotheses):
    - `centeredPrior (opt n) ⇒ P` weakly;
    - for every `m : ℕ` and `ε > 0`, `iteratedDeriv m (poissonCenteredKKT (opt n))` converges
      uniformly to `iteratedDeriv m (awgnKKTGap P)` on `(-a_n, a_n)`;
    - eventually every centered Poisson atom lies in `⋃_j [lo_j, hi_j]`;
    - for every `j` with `[lo_j, hi_j] ⊆ (-a₀, a₀)`, eventually the number of distinct centered
      Poisson atoms in `(lo_j, hi_j)` is `≤ m_j / 2`, and in `[lo_j, hi_j)` is `≤ (m_j + 1) / 2`. -/
theorem theorem5_part1_complete {a₀ : ℝ} (ha₀ : 0 < a₀)
    {b a : ℕ → ℝ} (hb_pos : ∀ n, 0 < b n) (ha_pos : ∀ n, 0 < a n)
    (hb_tend : Tendsto b atTop atTop) (ha_tend : Tendsto a atTop (nhds a₀))
    (opt : ∀ n, ShamaiOptimizer ((b n) ^ 2) (2 * a n * b n + (a n) ^ 2))
    {P : ProbabilityMeasure ℝ} (hP_supp : (P : Measure ℝ) (Icc (-a₀) a₀)ᶜ = 0)
    (hP_kkt : ∀ t ∈ Icc (-a₀) a₀, awgnKKTGap P t ≤ 0)
    {r : ℕ} (lo hi : Fin r → ℝ) (m : Fin r → ℕ) (hm : ∀ j, 1 ≤ m j)
    (houtside_P : ∀ t ∈ Icc (-a₀) a₀, (∀ j : Fin r, t ∉ Ioo (lo j) (hi j)) → awgnKKTGap P t < 0)
    (hderiv_P : ∀ j : Fin r, ∀ t ∈ Icc (lo j) (hi j), iteratedDeriv (m j) (awgnKKTGap P) t ≠ 0) :
    Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P) ∧
    (∀ (k : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
      ∀ t ∈ Ioo (-(a n)) (a n),
        |iteratedDeriv k (poissonCenteredKKT (opt n)) t - iteratedDeriv k (awgnKKTGap P) t| ≤ ε) ∧
    (∀ᶠ n : ℕ in atTop, ∀ i : Fin (opt n).k,
      ∃ j : Fin r, intensityToCentered (b n) (a n) ((opt n).pts i) ∈ Icc (lo j) (hi j)) ∧
    (∀ j : Fin r, Icc (lo j) (hi j) ⊆ Ioo (-a₀) a₀ → ∀ᶠ n : ℕ in atTop,
      (((Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))).filter
        (fun t => t ∈ Ioo (lo j) (hi j))).card ≤ m j / 2) ∧
      (((Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))).filter
        (fun t => t ∈ Ico (lo j) (hi j))).card ≤ (m j + 1) / 2)) := by
  have hP_tend : Tendsto (fun n => centeredPrior (opt n)) atTop (nhds P) :=
    centeredPrior_tendsto_awgn ha₀ hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_kkt
  have hCm : ∀ (k : ℕ) {ε : ℝ}, 0 < ε → ∀ᶠ n in atTop,
      (∀ l ≤ k, ContinuousOn (iteratedDeriv l (poissonCenteredKKT (opt n))) (Icc (-(a n)) (a n))) ∧
      (∀ l ≤ k, DifferentiableOn ℝ (iteratedDeriv l (poissonCenteredKKT (opt n))) (Ioo (-(a n)) (a n))) ∧
      ∀ t ∈ Ioo (-(a n)) (a n),
        |iteratedDeriv k (poissonCenteredKKT (opt n)) t - iteratedDeriv k (awgnKKTGap P) t| ≤ ε :=
    fun k ε hε => poissonCenteredKKT_Cm_tendsto ha₀ hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend k hε
  refine ⟨hP_tend, fun k ε hε => (hCm k hε).mono fun _ h => h.2.2, ?_, ?_⟩
  · -- Eventually every centered Poisson atom lies in `⋃_j Icc (lo j) (hi j)`:
    -- `K := Icc (-a₀) a₀ \ ⋃_j Ioo (lo j) (hi j)` is compact and `awgnKKTGap P < 0` on `K`.
    have ⟨hP_diff, hP_real⟩ := awgnDivC_differentiable_and_real ha₀.le hP_supp
    have hP_cont : Continuous (awgnKKTGap P) := by
      have heq : awgnKKTGap P = fun t : ℝ => (awgnDivC P (t : ℂ) - (awgnCap P : ℂ)).re := by
        ext t; unfold awgnKKTGap; rw [hP_real t, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [heq]; exact Complex.continuous_re.comp ((hP_diff.continuous.sub continuous_const).comp Complex.continuous_ofReal)
    set U_open : Set ℝ := ⋃ j : Fin r, Ioo (lo j) (hi j)
    have hU_isOpen : IsOpen U_open := isOpen_iUnion fun _ => isOpen_Ioo
    -- Expand `Icc (-a₀) a₀` slightly to `Icc (-(a₀ + δ)) (a₀ + δ)` so `awgnKKTGap P < -c < 0` on `Icc (-(a₀ + δ)) (a₀ + δ) \ U_open`:
    -- Wait: by compactness of `K := Icc (-a₀) a₀ \ U_open`, `∃ δ > 0, c > 0` with `awgnKKTGap P t ≤ -c` on `Icc (-(a₀ + δ)) (a₀ + δ) \ U_open`!
    have hex_dc : ∃ δ > 0, ∃ c > 0, ∀ t ∈ Icc (-(a₀ + δ)) (a₀ + δ),
        (∀ j : Fin r, t ∉ Ioo (lo j) (hi j)) → awgnKKTGap P t ≤ -c := by
      -- For every `t ∈ Icc (-a₀) a₀ \ U_open`, `awgnKKTGap P t < 0`; by openness of `{t | awgnKKTGap P t < 0} ∪ U_open`,
      -- this open set contains `Icc (-a₀) a₀`, hence contains `Icc (-(a₀ + δ)) (a₀ + δ)` for some `δ > 0`!
      set V : Set ℝ := {t : ℝ | awgnKKTGap P t < 0} ∪ U_open
      have hV_open : IsOpen V := (isOpen_lt hP_cont continuous_const).union hU_isOpen
      have hsub_V : Icc (-a₀) a₀ ⊆ V := fun t ht => by
        by_cases hU : t ∈ U_open
        · exact Or.inr hU
        · exact Or.inl (houtside_P t ht fun j hj => hU (mem_iUnion.mpr ⟨j, hj⟩))
      -- By compactness of `Icc (-a₀) a₀`, there exists `δ ∈ (0, 1]` such that `Icc (-(a₀ + δ)) (a₀ + δ) ⊆ V`:
      have hδ_ex : ∃ δ > 0, δ ≤ 1 ∧ Icc (-(a₀ + δ)) (a₀ + δ) ⊆ V := by
        have hcomp_Icc : IsCompact (Icc (-a₀) a₀) := isCompact_Icc
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := hcomp_Icc.exists_thickening_subset_open hV_open hsub_V
        refine ⟨min (δ / 2) 1, lt_min (half_pos hδ_pos) zero_lt_one, min_le_right _ _, fun t ht => hδ_sub ?_⟩
        rw [Metric.mem_thickening_iff]
        set t₀ := max (-a₀) (min a₀ t)
        refine ⟨t₀, ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, ?_⟩
        rw [Real.dist_eq]
        have h1 : |t - t₀| ≤ min (δ / 2) 1 := by
          dsimp [t₀]
          by_cases h1 : t < -a₀
          · rw [min_eq_right (by linarith), max_eq_left h1.le, abs_of_nonpos (by linarith)]; linarith [ht.1]
          · push_neg at h1
            by_cases h2 : a₀ < t
            · rw [min_eq_left h2.le, max_eq_right (by linarith), abs_of_nonneg (by linarith)]; linarith [ht.2]
            · push_neg at h2
              rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
              exact le_min (half_pos hδ_pos).le zero_le_one
        exact lt_of_le_of_lt (h1.trans (min_le_left _ _)) (half_lt_self hδ_pos)
      obtain ⟨δ, hδ_pos, _, hδ_sub⟩ := hδ_ex
      set K_δ : Set ℝ := Icc (-(a₀ + δ)) (a₀ + δ) \ U_open
      have hK_comp : IsCompact K_δ := isCompact_Icc.diff hU_isOpen
      rcases K_δ.eq_empty_or_nonempty with hemp | hne
      · refine ⟨δ, hδ_pos, 1, zero_lt_one, fun t ht hnot => ?_⟩
        have hmem : t ∈ K_δ := ⟨ht, fun hU => by obtain ⟨j, hj⟩ := mem_iUnion.mp hU; exact hnot j hj⟩
        rw [hemp] at hmem; exact hmem.elim
      · obtain ⟨t_max, ht_max, hmax⟩ := hK_comp.exists_isMaxOn hne hP_cont.continuousOn
        have hlt0 : awgnKKTGap P t_max < 0 := by
          rcases hδ_sub ht_max.1 with h1 | h2
          · exact h1
          · exact (ht_max.2 h2).elim
        refine ⟨δ, hδ_pos, -awgnKKTGap P t_max, neg_pos.mpr hlt0, fun t ht hnot => ?_⟩
        have hmem : t ∈ K_δ := ⟨ht, fun hU => by obtain ⟨j, hj⟩ := mem_iUnion.mp hU; exact hnot j hj⟩
        have hle : awgnKKTGap P t ≤ awgnKKTGap P t_max := hmax hmem
        linarith
    obtain ⟨δ, hδ_pos, c, hc_pos, hneg_P⟩ := hex_dc
    have hunif := poissonCenteredKKTC_tendsto_uniform (R := a₀ + δ + 1) ha₀ (by linarith)
      hb_pos ha_pos hb_tend ha_tend opt hP_supp hP_tend
    have hev_unif := (Metric.tendstoUniformlyOn_iff.mp hunif) (c / 2) (half_pos hc_pos)
    have hev_a : ∀ᶠ n in atTop, a n ≤ a₀ + δ := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) δ hδ_pos
      filter_upwards [eventually_ge_atTop N] with n hn
      linarith [(abs_lt.mp (Real.dist_eq _ _ ▸ hN n hn)).2]
    filter_upwards [hev_unif, hev_a] with n hunif_n ha_le i
    set t := intensityToCentered (b n) (a n) ((opt n).pts i)
    have ht_mem := intensityToCentered_mem (hb_pos n).le (ha_pos n) ((opt n).pts_mem i).1 ((opt n).pts_mem i).2
    have ht_0 := poissonCenteredKKT_eq_zero_of_atom (hb_pos n).le (opt n) i
    by_contra hnot
    push_neg at hnot
    have ht_Icc : t ∈ Icc (-(a₀ + δ)) (a₀ + δ) := ⟨by linarith [ht_mem.1], by linarith [ht_mem.2]⟩
    have hP_le : awgnKKTGap P t ≤ -c := hneg_P t ht_Icc fun j hj => hnot j ⟨hj.1.le, hj.2.le⟩
    have ht_ball : (t : ℂ) ∈ closedBall (0 : ℂ) (a₀ + δ + 1) := by
      rw [mem_closedBall_iff_norm, sub_zero, Complex.norm_real, Real.norm_eq_abs]
      linarith [abs_le.mpr ht_Icc]
    have hclose := hunif_n (t : ℂ) ht_ball
    rw [dist_eq_norm] at hclose
    have hre_diff : |awgnKKTGap P t - poissonCenteredKKT (opt n) t| < c / 2 := by
      have heq : awgnKKTGap P t - poissonCenteredKKT (opt n) t =
          ((awgnDivC P (t : ℂ) - (awgnCap P : ℂ)) - poissonCenteredKKTC (opt n) (t : ℂ)).re := by
        unfold awgnKKTGap
        rw [poissonCenteredKKTC_real_eq (hb_pos n) (ha_pos n) (opt n) (by linarith [hb_pos n, ht_mem.1]),
          hP_real t, Complex.sub_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [heq]; exact (Complex.abs_re_le_norm _).trans_lt hclose
    linarith [(abs_lt.mp hre_diff).1]
  · -- Interior/endpoint atom caps via `theorem5_support_transfer_full`!
    intro j hj_sub
    have ⟨hP_diff, hP_real⟩ := awgnDivC_differentiable_and_real ha₀.le hP_supp
    -- `iteratedDeriv (m j) (awgnKKTGap P)` is continuous and nonzero on compact `Icc (lo j) (hi j)`, so bounded below by `c_j > 0`:
    have hiter_cont : Continuous (iteratedDeriv (m j) (awgnKKTGap P)) := by
      have hP_ana : AnalyticOnNhd ℂ (fun z => awgnDivC P z - (awgnCap P : ℂ)) univ :=
        (hP_diff.sub (differentiable_const _)).differentiableOn.analyticOnNhd isOpen_univ
      have hana_iter : ∀ k : ℕ, AnalyticOnNhd ℂ (iteratedDeriv k (fun z => awgnDivC P z - (awgnCap P : ℂ))) univ := by
        intro k
        induction k with
        | zero => simpa [iteratedDeriv_zero] using hP_ana
        | succ k ih => simpa [iteratedDeriv_succ] using ih.deriv
      have heq : ∀ k : ℕ, iteratedDeriv k (awgnKKTGap P) =
          fun t : ℝ => (iteratedDeriv k (fun z => awgnDivC P z - (awgnCap P : ℂ)) (t : ℂ)).re := by
        intro k
        induction k with
        | zero => ext t; unfold awgnKKTGap; simp [hP_real t]
        | succ k ih =>
          ext t; rw [iteratedDeriv_succ, iteratedDeriv_succ, ih]
          have hd := (hana_iter k (t : ℂ) trivial).differentiableAt.hasDerivAt
          exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (by simpa using hd.comp_ofReal)).deriv
      rw [heq (m j)]
      exact Complex.continuous_re.comp (((hana_iter (m j)).continuousOn.comp_continuous
        Complex.continuous_ofReal fun _ => trivial))
    have hcj_ex : ∃ c_j > 0, ∀ t ∈ Icc (lo j) (hi j), c_j ≤ |iteratedDeriv (m j) (awgnKKTGap P) t| := by
      rcases (Icc (lo j) (hi j)).eq_empty_or_nonempty with hemp | hne
      · exact ⟨1, zero_lt_one, fun t ht => by rw [hemp] at ht; exact ht.elim⟩
      · obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hiter_cont.abs.continuousOn)
        exact ⟨|iteratedDeriv (m j) (awgnKKTGap P) t₀|, abs_pos.mpr (hderiv_P j t₀ ht₀), fun t ht => hmin ht⟩
    obtain ⟨c_j, hcj_pos, hcj_le⟩ := hcj_ex
    -- Eventually `Icc (lo j) (hi j) ⊆ Ioo (-(a n)) (a n)`:
    have hsub_ev : ∀ᶠ n in atTop, Icc (lo j) (hi j) ⊆ Ioo (-(a n)) (a n) := by
      rcases lt_or_ge (hi j) (lo j) with hlt | hle
      · exact Eventually.of_forall fun _ _ ht => by linarith [ht.1, ht.2]
      · have hlo_gt : -a₀ < lo j := (hj_sub ⟨le_rfl, hle⟩).1
        have hhi_lt : hi j < a₀ := (hj_sub ⟨hle, le_rfl⟩).2
        have hδ : 0 < min (lo j + a₀) (a₀ - hi j) := lt_min (by linarith) (by linarith)
        obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp ha_tend) (min (lo j + a₀) (a₀ - hi j)) hδ
        filter_upwards [eventually_ge_atTop N] with n hn
        have hdist := abs_lt.mp (Real.dist_eq _ _ ▸ hN n hn)
        intro t ht
        exact ⟨by linarith [ht.1, hdist.1, min_le_left (lo j + a₀) (a₀ - hi j)],
          by linarith [ht.2, hdist.1, min_le_right (lo j + a₀) (a₀ - hi j)]⟩
    have hCm_j := hCm (m j) (half_pos hcj_pos)
    filter_upwards [hsub_ev, hCm_j] with n hsub_n ⟨hcont_n, hdiff_n, hclose_n⟩
    have hsub_Icc : Icc (lo j) (hi j) ⊆ Icc (-(a n)) (a n) := hsub_n.trans Ioo_subset_Icc_self
    have hf_le : ∀ x ∈ Icc (lo j) (hi j), poissonCenteredKKT (opt n) x ≤ 0 := fun x hx =>
      poissonCenteredKKT_le_zero (hb_pos n).le (ha_pos n) (opt n) (hsub_Icc hx).1 (hsub_Icc hx).2
    have hne_n : ∀ x ∈ Ioo (lo j) (hi j), iteratedDeriv (m j) (poissonCenteredKKT (opt n)) x ≠ 0 := by
      intro x hx
      have h1 := hclose_n x (hsub_n ⟨hx.1.le, hx.2.le⟩)
      have h2 := hcj_le x ⟨hx.1.le, hx.2.le⟩
      intro h0; rw [h0, zero_sub, abs_neg] at h1; linarith
    set S_all := Finset.univ.image (fun i : Fin (opt n).k => intensityToCentered (b n) (a n) ((opt n).pts i))
    have hS_zero : ∀ t ∈ S_all, poissonCenteredKKT (opt n) t = 0 := fun t ht => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ht
      exact poissonCenteredKKT_eq_zero_of_atom (hb_pos n).le (opt n) i
    constructor
    · exact support_transfer_interior_atom_cap (hm j)
        (fun k hk => (hcont_n k hk.le).mono hsub_Icc)
        (fun k hk => (hdiff_n k hk.le).mono (Ioo_subset_Icc_self.trans hsub_n))
        hf_le hne_n
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t ht => hS_zero t (Finset.mem_filter.mp ht).1)
    · exact support_transfer_endpoint_atom_cap (hm j)
        (fun k hk => (hcont_n k hk.le).mono hsub_Icc)
        (fun k hk => (hdiff_n k hk.le).mono (Ioo_subset_Icc_self.trans hsub_n))
        hf_le hne_n
        (fun t ht => (Finset.mem_filter.mp ht).2)
        (fun t ht => hS_zero t (Finset.mem_filter.mp ht).1)

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
