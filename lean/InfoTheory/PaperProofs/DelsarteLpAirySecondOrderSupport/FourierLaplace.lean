import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Fourier Inversion, Uniqueness, and Half-Plane Paley–Wiener Representation

This module provides the elementary complex-analytic and Fourier-analytic tools used in
Theorem 1 (Airy Sign Uncertainty):
1. `fourier_inversion_signed`: for finite Borel measures `μ₁, μ₂` whose Fourier transform
   `F(v) = ∫ e^{ivτ} dμ₁ - ∫ e^{ivτ} dμ₂` lies in `L¹(ℝ)`, `dμ₁ - dμ₂ = ρ dλ` where
   `ρ(τ) = ((2π)⁻¹ ∫ F(v) e^{-ivτ} dv).re` is continuous.
2. `measure_eq_of_fourier_eq_zero`: Fourier uniqueness for finite Borel measures on `ℝ`.
3. `halfplane_laplace_rep`: for `G` holomorphic on `{Re w > 0}`, continuous on `{Re w ≥ 0}`,
   with `‖G(u + iv)‖ ≤ C / (1 + |v|)⁴` uniformly for `u ≥ 0`, its boundary inverse Fourier
   transform `g̃(x) = (2π)⁻¹ ∫ G(iv) e^{-ivx} dv` vanishes on `(0, ∞)`, is bounded and `C¹`
   with bounded derivative, and satisfies `G(w) = ∫_{-∞}^0 e^{wx} g̃(x) dx` for all `Re w > 0`.
-/

open MeasureTheory Real Complex Filter Topology Set
open scoped ContDiff

namespace InfoTheory.PaperProofs.DelsarteLpAirySecondOrder

/-! ### Part 1: Gaussian Fourier transform helper -/

/-- Complex Gaussian Fourier integral: for `ε > 0` and `a : ℝ`,
`∫ v : ℝ, Complex.exp (-ε * v^2 + I * v * a) = √(π / ε) * exp (-a^2 / (4 * ε))`. -/
lemma integral_cexp_neg_mul_sq_add_I_mul {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∫ v : ℝ, Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2 + Complex.I * (v : ℂ) * (a : ℂ)) =
      (Real.sqrt (Real.pi / ε) * Real.exp (-a ^ 2 / (4 * ε)) : ℝ) := by
  have h1 := integral_cexp_quadratic (b := -(ε : ℂ)) (c := Complex.I * (a : ℂ)) (d := 0)
    (by simp [hε])
  have hrew : (fun v : ℝ => Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2 + Complex.I * (v : ℂ) * (a : ℂ))) =
      fun v : ℝ => Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2 + Complex.I * (a : ℂ) * (v : ℂ) + 0) := by
    ext v; congr 1; ring
  rw [hrew, h1]
  have hsq : (Real.pi / -(-(ε : ℂ))) ^ (1 / 2 : ℂ) = (Real.sqrt (Real.pi / ε) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_div, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity : 0 ≤ Real.pi / ε)]
    congr 1; exact (Real.sqrt_eq_rpow _).symm
  have hexp : 0 - (Complex.I * (a : ℂ)) ^ 2 / (4 * -(ε : ℂ)) = ((-a ^ 2 / (4 * ε) : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq]; push_cast; ring
  rw [hsq, hexp, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Real Gaussian integral `∫ x : ℝ, (2 √(πε))⁻¹ exp(-x² / (4ε)) = 1`. -/
lemma integral_gaussian_kernel_eq_one {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    ∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) = 1 := by
  rw [integral_const_mul]
  have hrew : (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (4 * ε))) =
      fun τ => Real.exp (-(1 / (4 * ε)) * (τ - y) ^ 2) := by ext τ; congr 1; ring
  rw [hrew, integral_sub_right_eq_self (f := fun x => Real.exp (-(1 / (4 * ε)) * x ^ 2)) y,
    integral_gaussian]
  have hsimp : Real.sqrt (Real.pi / (1 / (4 * ε))) = 2 * Real.sqrt (Real.pi * ε) := by
    rw [div_div_eq_mul_div, div_one, show Real.pi * (4 * ε) = 4 * (Real.pi * ε) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  rw [hsimp, inv_mul_cancel₀ (by positivity)]

/-! ### Part 2: Fourier inversion and uniqueness for finite signed measures -/

set_option maxHeartbeats 600000 in
/-- Fourier inversion for finite Borel measures `μ₁, μ₂`: if their Fourier transform
`F(v) = ∫ e^{ivτ} dμ₁ - ∫ e^{ivτ} dμ₂` is in `L¹(ℝ)`, then for every `φ ∈ C_c(ℝ)`,
`(∫ τ, φ τ ∂μ₁) - (∫ τ, φ τ ∂μ₂) = ∫ τ, φ τ * ρ τ`, where
`ρ(τ) = ((2π)⁻¹ ∫ v, F(v) e^{-ivτ} dv).re` is continuous. -/
theorem fourier_inversion_signed (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (hF_int : Integrable (fun v : ℝ =>
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂) volume) :
    let F : ℝ → ℂ := fun v =>
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂
    let ρ : ℝ → ℝ := fun τ => ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))).re
    Continuous ρ ∧
    ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ →
      (∫ τ : ℝ, φ τ ∂μ₁) - (∫ τ : ℝ, φ τ ∂μ₂) = ∫ τ : ℝ, φ τ * ρ τ := by
  intro F ρ
  -- 1. Continuity of `ρ` by dominated convergence:
  have hρ_cont : Continuous ρ := by
    refine Complex.continuous_re.comp (continuous_const.mul ?_)
    refine continuous_of_dominated (bound := fun v => ‖F v‖) ?_ ?_ hF_int.norm ?_
    · intro τ
      exact hF_int.aestronglyMeasurable.mul
        ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable)
    · intro τ
      filter_upwards with v
      rw [norm_mul]
      have h1 : ‖Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]; simp
      rw [h1, mul_one]
    · filter_upwards with v
      exact continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  refine ⟨hρ_cont, fun φ hφ hsupp => ?_⟩
  -- 2. For `ε > 0`, compute `I(ε) := (2π)⁻¹ ∫ v, exp(-ε v²) F(v) (∫ τ, φ(τ) exp(-I v τ) dτ) dv` two ways!
  have hφ_int : Integrable φ volume := hφ.integrable_of_hasCompactSupport hsupp
  obtain ⟨Mφ, hMφ⟩ := hsupp.exists_bound_of_continuous hφ
  have hφ_bdd : ∀ x, |φ x| ≤ max Mφ 1 := fun x =>
    le_trans (by simpa [Real.norm_eq_abs] using hMφ x) (le_max_left _ _)
  let Bφ : ℝ := max Mφ 1
  have hBφ_pos : 0 < Bφ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Define `I(ε)` for `ε > 0`:
  let φhat : ℝ → ℂ := fun v => ∫ τ : ℝ, (φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))
  have hφhat_le : ∀ v, ‖φhat v‖ ≤ ∫ τ : ℝ, |φ τ| := by
    intro v
    calc ‖φhat v‖ ≤ ∫ τ : ℝ, ‖(φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ τ : ℝ, |φ τ| := by
          congr 1; ext τ
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
  have hφhat_cont : Continuous φhat := by
    refine continuous_of_dominated (bound := fun τ => |φ τ|) ?_ ?_ hφ_int.abs ?_
    · intro v
      exact ((Complex.continuous_ofReal.comp hφ).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
    · intro v; filter_upwards with τ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
    · filter_upwards with τ
      exact continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
  -- Way 1: as `ε ↓ 0`, `(2π)⁻¹ ∫ v, exp(-ε v²) F(v) φhat(v) dv → ∫ τ, φ(τ) * ((2π)⁻¹ ∫ v, F(v) exp(-I v τ) dv) dτ`!
  have hlim1 : Tendsto (fun ε : ℝ => (2 * Real.pi : ℂ)⁻¹ *
        ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * F v * φhat v)
      (nhdsWithin 0 (Ioi 0))
      (nhds (∫ τ : ℝ, (φ τ : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))))) := by
    have hfub_lim : (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * φhat v =
        ∫ τ : ℝ, (φ τ : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) := by
      have hprod_int : Integrable (Function.uncurry fun v τ : ℝ =>
          F v * ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))) (volume.prod volume) := by
        have h1 : Integrable (fun p : ℝ × ℝ => ‖F p.1‖ * |φ p.2|) (volume.prod volume) :=
          hF_int.norm.mul_prod hφ_int.abs
        refine h1.mono' ?_ ?_
        · exact (hF_int.aestronglyMeasurable.comp_fst).mul
            (((Complex.continuous_ofReal.comp hφ).aestronglyMeasurable.comp_snd).mul
              (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
                (Complex.continuous_ofReal.comp continuous_snd))).aestronglyMeasurable)
        · filter_upwards with ⟨v, τ⟩
          change ‖F v * ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))‖ ≤ ‖F v‖ * |φ τ|
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]; simp
      have hswap := integral_integral_swap hprod_int
      have h1 : ∫ v : ℝ, F v * φhat v =
          ∫ v : ℝ, ∫ τ : ℝ, F v * ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) := by
        congr 1; ext v; exact (integral_const_mul (F v) _).symm
      rw [h1, hswap, ← integral_const_mul]
      congr 1; ext τ
      have hpull : ∫ v : ℝ, F v * ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) =
          (φ τ : ℂ) * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)) := by
        rw [← integral_const_mul]; congr 1; ext v; ring
      rw [hpull]; ring
    rw [← hfub_lim]
    refine tendsto_const_nhds.mul ?_
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun v => ‖F v‖ * (∫ τ : ℝ, |φ τ|)) ?_ ?_ (hF_int.norm.mul_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable).mul
        hF_int.aestronglyMeasurable).mul hφhat_cont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      filter_upwards with v
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-ε * v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hε, sq_nonneg v])
      have h1 : Real.exp (-ε * v ^ 2) * ‖F v‖ ≤ ‖F v‖ := by nlinarith [norm_nonneg (F v)]
      exact mul_le_mul h1 (hφhat_le v) (norm_nonneg _) (norm_nonneg _)
    · filter_upwards with v
      have hexp : Tendsto (fun ε : ℝ => (Real.exp (-ε * v ^ 2) : ℂ)) (nhdsWithin 0 (Ioi 0)) (nhds (1 : ℂ)) := by
        have h : Continuous (fun ε : ℝ => (Real.exp (-ε * v ^ 2) : ℂ)) :=
          Complex.continuous_ofReal.comp (Real.continuous_exp.comp ((continuous_id.neg).mul continuous_const))
        simpa using (h.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      simpa using (hexp.mul tendsto_const_nhds).mul tendsto_const_nhds
  -- Way 2: for each `ε > 0`, Fubini in `v, y` evaluates `(2π)⁻¹ ∫ v, exp(-ε v²) F(v) φhat(v) dv`
  -- as `(∫ y, (G_ε * φ)(y) ∂μ₁) - (∫ y, (G_ε * φ)(y) ∂μ₂)`!
  have heq_conv : ∀ ε > (0 : ℝ),
      (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * F v * φhat v =
      ((∫ y : ℝ, (∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ) ∂μ₁) -
       (∫ y : ℝ, (∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ) ∂μ₂) : ℝ) := by
    intro ε hε
    have hsingle : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        (2 * Real.pi : ℂ)⁻¹ *
          ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) *
            (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ) * φhat v =
        ((∫ y : ℝ, (∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ) ∂μ : ℝ) : ℂ) := by
      intro μ _
      -- First swap `∫ v` and `∫ y ∂μ`:
      have hexp_int : Integrable (fun v : ℝ => Real.exp (-ε * v ^ 2)) volume :=
        integrable_exp_neg_mul_sq hε
      have hprod1 : Integrable (Function.uncurry fun v y : ℝ =>
          (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)))
          (volume.prod μ) := by
        have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * (∫ τ : ℝ, |φ τ|)) (volume.prod μ) :=
          (hexp_int.mul_const _).mul_prod (integrable_const (1 : ℝ)) |>.congr (Filter.Eventually.of_forall fun p => by ring)
        refine hdom.mono' ?_ ?_
        · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
            (continuous_const.mul (continuous_fst.pow 2)))).mul (hφhat_cont.comp continuous_fst)).mul
            (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
              (Complex.continuous_ofReal.comp continuous_snd)))).aestronglyMeasurable
        · filter_upwards with ⟨v, y⟩
          change ‖(Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ ≤ _
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
            Complex.norm_exp]; simp only [mul_im, I_re, I_im, ofReal_re, ofReal_im, mul_zero, zero_mul,
              sub_zero, one_mul, zero_add, mul_re, sub_self, Real.exp_zero, mul_one]
          exact mul_le_mul_of_nonneg_left (hφhat_le v) (Real.exp_pos _).le
      have hrew1 : ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) *
            (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ) * φhat v =
          ∫ y : ℝ, (∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) ∂μ := by
        have h1 : ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) *
              (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ) * φhat v =
            ∫ v : ℝ, ∫ y : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          rw [mul_assoc, mul_comm (∫ y : ℝ, _ ∂μ), ← mul_assoc, ← integral_const_mul]
        rw [h1, integral_integral_swap hprod1]
      rw [hrew1, ← integral_const_mul]
      -- Now for each `y`, swap `∫ v` and `∫ τ` and evaluate the Gaussian integral!
      have hinner : ∀ y : ℝ,
          (2 * Real.pi : ℂ)⁻¹ *
            ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) =
          ((∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ : ℝ) : ℂ) := by
        intro y
        have hprod2 : Integrable (Function.uncurry fun v τ : ℝ =>
            (Real.exp (-ε * v ^ 2) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) *
              ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))) (volume.prod volume) := by
          have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-ε * p.1 ^ 2) * |φ p.2|) (volume.prod volume) :=
            hexp_int.mul_prod hφ_int.abs
          refine hdom.mono' ?_ ?_
          · exact (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
              (continuous_const.mul (continuous_fst.pow 2)))).mul
              (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul continuous_const))).mul
              ((Complex.continuous_ofReal.comp (hφ.comp continuous_snd)).mul
                (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst)).mul
                  (Complex.continuous_ofReal.comp continuous_snd))))).aestronglyMeasurable
          · filter_upwards with ⟨v, τ⟩
            change ‖(Real.exp (-ε * v ^ 2) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) *
              ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))‖ ≤ _
            rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
              Complex.norm_exp, Complex.norm_exp]; simp
        have hrew2 : ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) =
            ∫ τ : ℝ, (φ τ : ℂ) * ∫ v : ℝ, Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2 + Complex.I * (v : ℂ) * ((y - τ : ℝ) : ℂ)) := by
          have h1 : ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * φhat v * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) =
              ∫ v : ℝ, ∫ τ : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) *
                ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) := by
            congr 1; ext v
            rw [integral_const_mul]; ring
          rw [h1, integral_integral_swap hprod2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          dsimp only
          rw [← integral_const_mul]
          refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
          dsimp only
          rw [Complex.ofReal_exp]
          have h1' : Complex.exp ((-ε * v ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) *
                ((φ τ : ℂ) * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) =
              (φ τ : ℂ) * ((Complex.exp ((-ε * v ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))) *
                Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))) := by ring
          rw [h1', ← Complex.exp_add, ← Complex.exp_add]
          congr 2; push_cast; ring
        rw [hrew2, ← integral_const_mul]
        have hcast : ∫ a : ℝ, (2 * Real.pi : ℂ)⁻¹ * ((φ a : ℂ) * ∫ v : ℝ, Complex.exp (-(ε : ℂ) * (v : ℂ) ^ 2 + Complex.I * (v : ℂ) * ((y - a : ℝ) : ℂ))) =
            ∫ τ : ℝ, (((2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ : ℝ) : ℂ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
          dsimp only
          rw [integral_cexp_neg_mul_sq_add_I_mul hε (y - τ)]
          push_cast
          have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (Real.pi / ε) = (2 * Real.sqrt (Real.pi * ε))⁻¹ := by
            rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
            have hpi2 : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
            field_simp [Real.pi_pos.ne', Real.sqrt_pos.mpr Real.pi_pos |>.ne', Real.sqrt_pos.mpr hε |>.ne']
            nlinarith [hpi2]
          have hsqrtC : ((2 * Real.pi : ℂ)⁻¹ * (Real.sqrt (Real.pi / ε) : ℂ)) = ((2 * Real.sqrt (Real.pi * ε) : ℝ)⁻¹ : ℂ) := by
            exact_mod_cast hsqrt
          rw [← mul_assoc, mul_comm (2 * (Real.pi : ℂ))⁻¹ (φ τ : ℂ), mul_assoc, ← mul_assoc (2 * (Real.pi : ℂ))⁻¹, hsqrtC]
          push_cast; ring
        rw [hcast]
        exact integral_ofReal
      rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
      exact integral_ofReal
    -- Subtract `hsingle μ₁` and `hsingle μ₂`:
    have hint_m : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
        Integrable (fun v : ℝ => (Real.exp (-ε * v ^ 2) : ℂ) *
          (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ) * φhat v) volume := by
      intro μ _
      have hmeas : AEStronglyMeasurable (fun v : ℝ => ∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ) volume :=
        (continuous_of_dominated (bound := fun _ => (1 : ℝ))
          (fun v => (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (fun v => Filter.Eventually.of_forall fun y => by
            dsimp only [Function.comp_apply, Pi.mul_apply]; rw [Complex.norm_exp]; simp)
          (integrable_const (1 : ℝ))
          (Filter.Eventually.of_forall fun y => Complex.continuous_exp.comp
            ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      refine ((integrable_exp_neg_mul_sq hε).mul_const ((μ Set.univ).toReal * (∫ τ : ℝ, |φ τ|))).mono'
        (((Complex.continuous_ofReal.comp (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.pow 2)))).aestronglyMeasurable.mul hmeas).mul hφhat_cont.aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hμ_le : ‖∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ‖ ≤ (μ Set.univ).toReal := by
        calc ‖∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ‖
            ≤ ∫ y : ℝ, ‖Complex.exp (Complex.I * (v : ℂ) * (y : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
          _ = ∫ _ : ℝ, (1 : ℝ) ∂μ := by congr 1; ext y; rw [Complex.norm_exp]; simp
          _ = (μ Set.univ).toReal := by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]
      have h1 := mul_le_mul hμ_le (hφhat_le v) (norm_nonneg _) ENNReal.toReal_nonneg
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    have hsplit : ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * F v * φhat v =
        (∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ₁) * φhat v) -
        (∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * (∫ y : ℝ, Complex.exp (Complex.I * (v : ℂ) * (y : ℂ)) ∂μ₂) * φhat v) := by
      rw [← integral_sub (hint_m μ₁) (hint_m μ₂)]
      congr 1; ext v; dsimp only [F]; ring
    rw [hsplit, mul_sub, hsingle μ₁, hsingle μ₂, ← Complex.ofReal_sub]
  -- Way 2 limit as `ε ↓ 0`: `(G_ε * φ)(y) → φ(y)` boundedly for every `y`, so by DCT!
  have hconv_tend : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      Tendsto (fun ε : ℝ => ∫ y : ℝ, (∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ) ∂μ)
        (nhdsWithin 0 (Ioi 0)) (nhds (∫ y : ℝ, φ y ∂μ)) := by
    intro μ _
    refine tendsto_integral_filter_of_dominated_convergence (bound := fun _ => Bφ) ?_ ?_ (integrable_const Bφ) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      refine (continuous_of_dominated (bound := fun τ => (2 * Real.sqrt (Real.pi * ε))⁻¹ * |φ τ|) ?_ ?_
        (hφ_int.abs.const_mul _) ?_).aestronglyMeasurable
      · intro y
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_const.sub continuous_id).pow 2).neg.div_const _))).mul hφ).aestronglyMeasurable
      · intro y; filter_upwards with τ
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-(y - τ) ^ 2 / (4 * ε)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
        have h1 : (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) ≤ (2 * Real.sqrt (Real.pi * ε))⁻¹ := by
          nlinarith [show (0 : ℝ) < (2 * Real.sqrt (Real.pi * ε))⁻¹ by positivity]
        exact mul_le_mul_of_nonneg_right h1 (abs_nonneg (φ τ))
      · filter_upwards with τ
        exact ((continuous_const.mul (Real.continuous_exp.comp
          (((continuous_id.sub continuous_const).pow 2).neg.div_const _))).mul continuous_const)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      filter_upwards with y
      rw [Real.norm_eq_abs]
      have hG_int : Integrable (fun τ : ℝ => (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε))) volume := by
        have hrew : (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (4 * ε))) =
            fun τ => Real.exp (-(1 / (4 * ε)) * (τ - y) ^ 2) := by ext τ; congr 1; ring
        have h1 : Integrable (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (4 * ε))) volume := by
          rw [hrew]; exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right y
        exact h1.const_mul _
      calc |∫ τ : ℝ, (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ|
          ≤ ∫ τ : ℝ, |(2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε)) * φ τ| := abs_integral_le_integral_abs
        _ ≤ ∫ τ : ℝ, ((2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε))) * Bφ := by
            refine integral_mono ?_ (hG_int.mul_const Bφ) fun τ => ?_
            · exact ((hG_int.mul_const Bφ).mono'
                ((hG_int.aestronglyMeasurable.mul hφ.aestronglyMeasurable))
                (Filter.Eventually.of_forall fun τ => by
                  dsimp only [Pi.mul_apply]
                  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
                  exact mul_le_mul_of_nonneg_left (hφ_bdd τ) (by positivity))).abs
            · rw [abs_mul, abs_of_pos (by positivity)]
              exact mul_le_mul_of_nonneg_left (hφ_bdd τ) (by positivity)
        _ = Bφ := by rw [integral_mul_const, integral_gaussian_kernel_eq_one hε_pos y, one_mul]
    · filter_upwards with y
      -- Pointwise Gaussian approximation to the identity at `y`!
      rw [Metric.tendsto_nhds]
      intro δ hδ
      obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hφ.continuousAt (δ / 2) (by positivity)
      have htail : Tendsto (fun ε : ℝ => Real.sqrt 2 * Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ))
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hinv : Tendsto (fun ε : ℝ => -r ^ 2 / (8 * ε)) (nhdsWithin 0 (Ioi 0)) atBot := by
          have h8 : Tendsto (fun ε : ℝ => (8 : ℝ) * ε) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              (by
                have h := (tendsto_const_nhds (x := (8 : ℝ)) (f := nhdsWithin (0 : ℝ) (Ioi 0))).mul
                  (tendsto_id.mono_left nhdsWithin_le_nhds)
                rwa [mul_zero] at h)
              (by filter_upwards [self_mem_nhdsWithin] with x hx; exact Set.mem_Ioi.mpr (mul_pos (by norm_num) (Set.mem_Ioi.mp hx)))
          exact (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr (sq_pos_of_pos hr_pos))
            (tendsto_inv_nhdsGT_zero.comp h8)).congr (fun x => by change -r ^ 2 * (8 * x)⁻¹ = -r ^ 2 / (8 * x); ring)
        simpa using (tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hinv)).mul tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin, htail.eventually (Iio_mem_nhds (show (0 : ℝ) < δ / 2 by positivity))] with ε hε hε_small
      have hε_pos : 0 < ε := hε
      rw [Real.dist_eq]
      let G : ℝ → ℝ := fun τ => (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (4 * ε))
      let G₂ : ℝ → ℝ := fun τ => (2 * Real.sqrt (Real.pi * ε))⁻¹ * Real.exp (-(y - τ) ^ 2 / (8 * ε))
      have hG_int : Integrable G volume := by
        have hrew : (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (4 * ε))) =
            fun τ => Real.exp (-(1 / (4 * ε)) * (τ - y) ^ 2) := by ext τ; congr 1; ring
        have h1 : Integrable (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (4 * ε))) volume := by
          rw [hrew]; exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right y
        exact h1.const_mul _
      have hG₂_int : Integrable G₂ volume := by
        have hrew : (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (8 * ε))) =
            fun τ => Real.exp (-(1 / (8 * ε)) * (τ - y) ^ 2) := by ext τ; congr 1; ring
        have h1 : Integrable (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (8 * ε))) volume := by
          rw [hrew]; exact (integrable_exp_neg_mul_sq (by positivity)).comp_sub_right y
        exact h1.const_mul _
      have hG₂_val : ∫ τ : ℝ, G₂ τ = Real.sqrt 2 := by
        unfold G₂; rw [integral_const_mul]
        have hrew : (fun τ : ℝ => Real.exp (-(y - τ) ^ 2 / (8 * ε))) =
            fun τ => Real.exp (-(1 / (8 * ε)) * (τ - y) ^ 2) := by ext τ; congr 1; ring
        rw [hrew, integral_sub_right_eq_self (f := fun x => Real.exp (-(1 / (8 * ε)) * x ^ 2)) y, integral_gaussian]
        have hsimp : Real.sqrt (Real.pi / (1 / (8 * ε))) = 2 * Real.sqrt (Real.pi * ε) * Real.sqrt 2 := by
          rw [div_div_eq_mul_div, div_one, show Real.pi * (8 * ε) = 4 * (Real.pi * ε) * 2 by ring,
            Real.sqrt_mul (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
        rw [hsimp, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
      have hGφ_int : Integrable (fun τ => G τ * φ τ) volume :=
        (hG_int.mul_const Bφ).mono' (hG_int.aestronglyMeasurable.mul hφ.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun τ => by
            rw [Real.norm_eq_abs, abs_mul, abs_of_pos (show 0 < G τ by unfold G; positivity)]
            exact mul_le_mul_of_nonneg_left (hφ_bdd τ) (show 0 ≤ G τ by unfold G; positivity))
      have hdiff : (∫ τ : ℝ, G τ * φ τ) - φ y = ∫ τ : ℝ, G τ * (φ τ - φ y) := by
        have h1 : φ y = ∫ τ : ℝ, G τ * φ y := by
          rw [integral_mul_const, integral_gaussian_kernel_eq_one hε_pos y, one_mul]
        calc (∫ τ : ℝ, G τ * φ τ) - φ y
            = (∫ τ : ℝ, G τ * φ τ) - ∫ τ : ℝ, G τ * φ y := by rw [← h1]
          _ = ∫ τ : ℝ, (G τ * φ τ - G τ * φ y) := (integral_sub hGφ_int (hG_int.mul_const (φ y))).symm
          _ = ∫ τ : ℝ, G τ * (φ τ - φ y) := by congr 1; ext τ; ring
      change |(∫ τ : ℝ, G τ * φ τ) - φ y| < δ
      rw [hdiff]
      have hpt : ∀ τ : ℝ, |G τ * (φ τ - φ y)| ≤ G τ * (δ / 2) + G₂ τ * (Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ)) := by
        intro τ
        have hG_nn : 0 ≤ G τ := by unfold G; positivity
        have hG₂_nn : 0 ≤ G₂ τ := by unfold G₂; positivity
        by_cases hnear : |τ - y| < r
        · have hclose : |φ τ - φ y| < δ / 2 := by
            have := hr (by rwa [Real.dist_eq]); rwa [Real.dist_eq] at this
          rw [abs_mul, abs_of_nonneg hG_nn]
          have h1 := mul_le_mul_of_nonneg_left hclose.le hG_nn
          have h2 : 0 ≤ G₂ τ * (Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ)) := by positivity
          linarith
        · push Not at hnear
          have hsq : r ^ 2 ≤ (y - τ) ^ 2 := by
            have := pow_le_pow_left₀ hr_pos.le hnear 2; rw [sq_abs] at this; nlinarith
          have hG_le : G τ ≤ G₂ τ * Real.exp (-r ^ 2 / (8 * ε)) := by
            unfold G G₂; rw [mul_assoc, ← Real.exp_add]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
            have hdiv : -(y - τ) ^ 2 / (8 * ε) ≤ -r ^ 2 / (8 * ε) :=
              div_le_div_of_nonneg_right (by linarith) (by positivity)
            have hhalf : -(y - τ) ^ 2 / (4 * ε) = -(y - τ) ^ 2 / (8 * ε) + -(y - τ) ^ 2 / (8 * ε) := by ring
            linarith
          have hφ_le : |φ τ - φ y| ≤ 2 * Bφ := by
            calc |φ τ - φ y| ≤ |φ τ| + |φ y| := abs_sub _ _
              _ ≤ Bφ + Bφ := add_le_add (hφ_bdd τ) (hφ_bdd y)
              _ = 2 * Bφ := by ring
          rw [abs_mul, abs_of_nonneg hG_nn]
          have h1 := mul_le_mul hG_le hφ_le (abs_nonneg _) (by positivity)
          have h2 : 0 ≤ G τ * (δ / 2) := by positivity
          linarith
      have hdiff_int : Integrable (fun τ => G τ * (φ τ - φ y)) volume :=
        (hGφ_int.sub (hG_int.mul_const (φ y))).congr
          (Filter.Eventually.of_forall fun τ => (mul_sub (G τ) (φ τ) (φ y)).symm)
      calc |∫ τ : ℝ, G τ * (φ τ - φ y)|
          ≤ ∫ τ : ℝ, |G τ * (φ τ - φ y)| := abs_integral_le_integral_abs
        _ ≤ ∫ τ : ℝ, (G τ * (δ / 2) + G₂ τ * (Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ))) :=
            integral_mono hdiff_int.abs ((hG_int.mul_const _).add (hG₂_int.mul_const _)) hpt
        _ = (∫ τ : ℝ, G τ * (δ / 2)) + ∫ τ : ℝ, G₂ τ * (Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ)) :=
            integral_add (hG_int.mul_const _) (hG₂_int.mul_const _)
        _ = δ / 2 + Real.sqrt 2 * Real.exp (-r ^ 2 / (8 * ε)) * (2 * Bφ) := by
            rw [integral_mul_const, integral_mul_const, integral_gaussian_kernel_eq_one hε_pos y, hG₂_val]; ring
        _ < δ := by linarith
  -- Compare Way 1 and Way 2 limits as `ε ↓ 0` and take real parts!
  have hlim2 : Tendsto (fun ε : ℝ => (2 * Real.pi : ℂ)⁻¹ *
        ∫ v : ℝ, (Real.exp (-ε * v ^ 2) : ℂ) * F v * φhat v)
      (nhdsWithin 0 (Ioi 0))
      (nhds (((∫ y : ℝ, φ y ∂μ₁) - (∫ y : ℝ, φ y ∂μ₂) : ℝ) : ℂ)) := by
    have hsub := ((hconv_tend μ₁).sub (hconv_tend μ₂))
    have hC := (Complex.continuous_ofReal.tendsto _).comp hsub
    refine hC.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (heq_conv ε hε).symm
  have heqC := tendsto_nhds_unique hlim2 hlim1
  have heqR := congrArg Complex.re heqC
  rw [Complex.ofReal_re] at heqR
  rw [heqR]
  have hint_C : Integrable (fun τ : ℝ => (φ τ : ℂ) *
      ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))) volume := by
    have hcont : Continuous (fun τ : ℝ => (φ τ : ℂ) *
        ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))) := by
      refine (Complex.continuous_ofReal.comp hφ).mul (continuous_const.mul ?_)
      refine continuous_of_dominated (bound := fun v => ‖F v‖)
        (fun τ => hF_int.aestronglyMeasurable.mul
          ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable))
        (fun τ => Filter.Eventually.of_forall fun v => by rw [norm_mul, Complex.norm_exp]; simp)
        hF_int.norm
        (Filter.Eventually.of_forall fun v => continuous_const.mul
          (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)))
    exact hcont.integrable_of_hasCompactSupport (hsupp.comp_left Complex.ofReal_zero |>.mul_right)
  have hre_int := Complex.reCLM.integral_comp_comm hint_C
  rw [← Complex.reCLM_apply, ← hre_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun τ => ?_)
  change ((φ τ : ℂ) * ((2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, F v * Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ)))).re = φ τ * ρ τ
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Fourier uniqueness for finite Borel measures on `ℝ`: if `∫ e^{ivτ} dμ₁ = ∫ e^{ivτ} dμ₂`
for all `v : ℝ`, then `μ₁ = μ₂`. -/
theorem measure_eq_of_fourier_eq_zero (μ₁ μ₂ : Measure ℝ) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    (h0 : ∀ v : ℝ,
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂ = 0) :
    μ₁ = μ₂ := by
  have hF_int : Integrable (fun v : ℝ =>
      (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
        ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂) volume := by
    have : (fun v : ℝ =>
        (∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₁) -
          ∫ τ : ℝ, Complex.exp (Complex.I * (v : ℂ) * (τ : ℂ)) ∂μ₂) = 0 := funext h0
    rw [this]; exact integrable_zero _ _ _
  have hinv := (fourier_inversion_signed μ₁ μ₂ hF_int).2
  have hcc : ∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → ∫ τ, φ τ ∂μ₁ = ∫ τ, φ τ ∂μ₂ := by
    intro φ hφ hsupp
    have h1 := hinv φ hφ hsupp
    have hzero : ∫ τ : ℝ, φ τ * ((2 * Real.pi : ℂ)⁻¹ *
        ∫ v : ℝ, ((∫ t, Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) ∂μ₁) -
          ∫ t, Complex.exp (Complex.I * (v : ℂ) * (t : ℂ)) ∂μ₂) *
          Complex.exp (-Complex.I * (v : ℂ) * (τ : ℂ))).re = 0 := by
      refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun τ => ?_)
      simp [h0]
    rw [hzero] at h1
    linarith
  -- Deduce `μ₁ (Ioc a b) = μ₂ (Ioc a b)` for all `a < b` by monotone approximation with trapezoids!
  refine Measure.ext_of_Ioc μ₁ μ₂ fun a b hab => ?_
  -- Piecewise linear trapezoid `ψ_n` equal to `1` on `[a + 1/n, b]` and `0` outside `(a, b + 1/n)`!
  let ψ : ℕ → ℝ → ℝ := fun n x =>
    let δ : ℝ := (b - a) / ((n : ℝ) + 2)
    min 1 (max 0 (min ((x - a) / δ) ((b + δ - x) / δ)))
  have hψ_cont : ∀ n, Continuous (ψ n) := fun n => by
    dsimp only [ψ]
    exact continuous_const.min (continuous_const.max
      (((continuous_id.sub continuous_const).div_const _).min
        ((continuous_const.sub continuous_id).div_const _)))
  have hψ_supp : ∀ n, HasCompactSupport (ψ n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := a) (b := b + (b - a) / ((n : ℝ) + 2))) ?_
    intro x hx
    rw [Function.mem_support] at hx
    dsimp only [ψ] at hx
    have hδ : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : (x - a) / ((b - a) / ((n : ℝ) + 2)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have h2 : min ((x - a) / ((b - a) / ((n : ℝ) + 2))) ((b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2))) ≤ 0 :=
        le_trans (min_le_left _ _) h1
      have h3 : max 0 (min ((x - a) / ((b - a) / ((n : ℝ) + 2))) ((b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2)))) = 0 :=
        max_eq_left h2
      rw [h3, min_eq_right zero_le_one] at hx; exact hx rfl
    · by_contra hgt; push Not at hgt
      have h1 : (b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have h2 : min ((x - a) / ((b - a) / ((n : ℝ) + 2))) ((b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2))) ≤ 0 :=
        le_trans (min_le_right _ _) h1
      have h3 : max 0 (min ((x - a) / ((b - a) / ((n : ℝ) + 2))) ((b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2)))) = 0 :=
        max_eq_left h2
      rw [h3, min_eq_right zero_le_one] at hx; exact hx rfl
  have hψ_bdd : ∀ n x, ‖ψ n x‖ ≤ 1 := fun n x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
    exact min_le_left _ _
  have hψ_tend : ∀ x, Tendsto (fun n => ψ n x) atTop (nhds ((Ioc a b).indicator (fun _ => (1 : ℝ)) x)) := by
    intro x
    by_cases hx : x ∈ Ioc a b
    · rw [Set.indicator_of_mem hx]
      refine tendsto_const_nhds.congr' ?_
      have hpos : 0 < x - a := sub_pos.mpr hx.1
      obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (x - a))
      filter_upwards [eventually_ge_atTop N] with n hn
      dsimp only [ψ]
      have hδ_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      have hδ_le : (b - a) / ((n : ℝ) + 2) ≤ x - a := by
        rw [div_le_iff₀ (by positivity)]
        have h1 : (b - a) / (x - a) < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))
        rw [div_lt_iff₀ hpos] at h1; linarith
      have h1 : 1 ≤ (x - a) / ((b - a) / ((n : ℝ) + 2)) := (one_le_div hδ_pos).mpr hδ_le
      have h2 : 1 ≤ (b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2)) :=
        (one_le_div hδ_pos).mpr (by linarith [hx.2])
      have h3 : 1 ≤ min ((x - a) / ((b - a) / ((n : ℝ) + 2))) ((b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2))) :=
        le_min h1 h2
      rw [max_eq_right (le_trans zero_le_one h3), min_eq_left h3]
    · rw [Set.indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' ?_
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hle | hgt
      · filter_upwards with n
        dsimp only [ψ]
        have hδ_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have h1 : (x - a) / ((b - a) / ((n : ℝ) + 2)) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
        rw [max_eq_left (le_trans (min_le_left _ _) h1), min_eq_right zero_le_one]
      · have hpos : 0 < x - b := sub_pos.mpr hgt
        obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (x - b))
        filter_upwards [eventually_ge_atTop N] with n hn
        dsimp only [ψ]
        have hδ_pos : 0 < (b - a) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hδ_le : (b - a) / ((n : ℝ) + 2) ≤ x - b := by
          rw [div_le_iff₀ (by positivity)]
          have h1 : (b - a) / (x - b) < (n : ℝ) + 2 := lt_of_lt_of_le hN (by exact_mod_cast le_trans hn (Nat.le_add_right n 2))
          rw [div_lt_iff₀ hpos] at h1; linarith
        have h1 : (b + (b - a) / ((n : ℝ) + 2) - x) / ((b - a) / ((n : ℝ) + 2)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le
        rw [max_eq_left (le_trans (min_le_right _ _) h1), min_eq_right zero_le_one]
  have hlim_μ : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      Tendsto (fun n => ∫ x, ψ n x ∂μ) atTop (nhds ((μ (Ioc a b)).toReal)) := by
    intro μ _
    have h1 := tendsto_integral_of_dominated_convergence (μ := μ) (fun _ => (1 : ℝ))
      (fun n => (hψ_cont n).aestronglyMeasurable) (integrable_const (1 : ℝ))
      (fun n => Filter.Eventually.of_forall (hψ_bdd n))
      (Filter.Eventually.of_forall hψ_tend)
    rwa [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at h1
  have heq_toReal : (μ₁ (Ioc a b)).toReal = (μ₂ (Ioc a b)).toReal :=
    tendsto_nhds_unique (hlim_μ μ₁) ((hlim_μ μ₂).congr fun n => (hcc (ψ n) (hψ_cont n) (hψ_supp n)).symm)
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ₁ _) (measure_ne_top μ₂ _)).mp heq_toReal

/-! ### Part 3: Half-plane Paley–Wiener Laplace representation -/

set_option maxHeartbeats 1200000 in
/-- For `G : ℂ → ℂ` holomorphic on `{Re w > 0}`, continuous on `{Re w ≥ 0}`, with
`‖G(u + iv)‖ ≤ C / (1 + |v|)⁴` uniformly for `u ≥ 0, v ∈ ℝ`, its boundary inverse Fourier
transform `g̃(x) := (2π)⁻¹ ∫ v, G(iv) e^{-ivx} dv` vanishes on `(0, ∞)`, is bounded and `C¹`
with bounded derivative, and satisfies `G(w) = ∫_{x ≤ 0} e^{wx} g̃(x) dx` for all `Re w > 0`. -/
theorem halfplane_laplace_rep {G : ℂ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hG_holo : DifferentiableOn ℂ G {w : ℂ | 0 < w.re})
    (hG_cont : ContinuousOn G {w : ℂ | 0 ≤ w.re})
    (hG_bound : ∀ (u v : ℝ), 0 ≤ u → ‖G ((u : ℂ) + Complex.I * (v : ℂ))‖ ≤ C / (1 + |v|) ^ 4) :
    let gtilde : ℝ → ℂ := fun x =>
      (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))
    (∃ M ≥ 0, ∀ x : ℝ, ‖gtilde x‖ ≤ M) ∧
    (∃ gtilde' : ℝ → ℂ, (∀ x : ℝ, HasDerivAt gtilde (gtilde' x) x) ∧ ∃ M' ≥ 0, ∀ x : ℝ, ‖gtilde' x‖ ≤ M') ∧
    (∀ x > (0 : ℝ), gtilde x = 0) ∧
    (∀ w : ℂ, 0 < w.re → G w = ∫ x in Iic (0 : ℝ), Complex.exp (w * (x : ℂ)) * gtilde x) := by
  intro gtilde
  -- Integrability of `(1 + |v|)^{-2}`, `(1 + |v|)^{-3}`, `(1 + |v|)^{-4}` on `ℝ`:
  have hint_inv_sq : Integrable (fun v : ℝ => 1 / (1 + |v|) ^ 2) volume := by
    have h1 : Integrable (fun v : ℝ => (1 + v ^ 2)⁻¹) volume := integrable_inv_one_add_sq
    have hcont : Continuous (fun v : ℝ => (1 : ℝ) / (1 + |v|) ^ 2) :=
      continuous_const.div ((continuous_const.add continuous_abs).pow 2)
        fun v => (sq_pos_of_pos (by linarith [abs_nonneg v] : 0 < 1 + |v|)).ne'
    refine (h1.const_mul 2).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h2 : 1 / (1 + |v|) ^ 2 ≤ 2 * (1 + v ^ 2)⁻¹ := by
      rw [div_le_iff₀ (by positivity), mul_comm, ← mul_assoc, mul_comm ((1 + |v|) ^ 2), mul_assoc]
      have hpos : 0 < 1 + v ^ 2 := by positivity
      rw [← div_eq_mul_inv, ← mul_div_assoc, one_le_div hpos]
      nlinarith [sq_abs v, abs_nonneg v]
    exact h2
  have hint_inv4 : Integrable (fun v : ℝ => C / (1 + |v|) ^ 4) volume := by
    have hcont : Continuous (fun v : ℝ => C / (1 + |v|) ^ 4) :=
      continuous_const.div ((continuous_const.add continuous_abs).pow 4)
        fun v => (pow_pos (by linarith [abs_nonneg v] : 0 < 1 + |v|) 4).ne'
    refine (hint_inv_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hge : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
    have h1 : (1 + |v|) ^ 2 ≤ (1 + |v|) ^ 4 := by
      have hsq : 1 ≤ (1 + |v|) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 + |v|)]
    have h2 : 1 / (1 + |v|) ^ 4 ≤ 1 / (1 + |v|) ^ 2 := one_div_le_one_div_of_le (by positivity) h1
    calc C / (1 + |v|) ^ 4 = C * (1 / (1 + |v|) ^ 4) := by ring
      _ ≤ C * (1 / (1 + |v|) ^ 2) := mul_le_mul_of_nonneg_left h2 hC
  have hint_v_inv4 : Integrable (fun v : ℝ => |v| * (C / (1 + |v|) ^ 4)) volume := by
    have hcont : Continuous (fun v : ℝ => |v| * (C / (1 + |v|) ^ 4)) :=
      continuous_abs.mul (continuous_const.div ((continuous_const.add continuous_abs).pow 4)
        fun v => (pow_pos (by linarith [abs_nonneg v] : 0 < 1 + |v|) 4).ne')
    refine (hint_inv_sq.const_mul C).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with v
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hge : 1 ≤ 1 + |v| := by linarith [abs_nonneg v]
    have h1 : |v| ≤ (1 + |v|) ^ 2 := by nlinarith [abs_nonneg v]
    have h2 : |v| / (1 + |v|) ^ 4 ≤ 1 / (1 + |v|) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg (1 + |v|)]
    calc |v| * (C / (1 + |v|) ^ 4) = C * (|v| / (1 + |v|) ^ 4) := by ring
      _ ≤ C * (1 / (1 + |v|) ^ 2) := mul_le_mul_of_nonneg_left h2 hC
  -- Continuity and integrability of `v ↦ G(u + iv)` for every `u ≥ 0`:
  have hGu_cont : ∀ u ≥ (0 : ℝ), Continuous (fun v : ℝ => G ((u : ℂ) + Complex.I * (v : ℂ))) := fun u hu =>
    hG_cont.comp_continuous (continuous_const.add (continuous_const.mul Complex.continuous_ofReal))
      fun v => by simp [hu]
  have hGu_int : ∀ u ≥ (0 : ℝ), Integrable (fun v : ℝ => G ((u : ℂ) + Complex.I * (v : ℂ))) volume := fun u hu =>
    hint_inv4.mono' (hGu_cont u hu).aestronglyMeasurable (Filter.Eventually.of_forall fun v => hG_bound u v hu)
  -- 1. Uniform bound on `gtilde`:
  have hG0_cont : Continuous (fun v : ℝ => G (Complex.I * (v : ℂ))) :=
    (hGu_cont 0 (le_refl 0)).congr fun v => by simp
  have hgt_bdd : ∃ M ≥ 0, ∀ x : ℝ, ‖gtilde x‖ ≤ M := by
    refine ⟨(2 * Real.pi)⁻¹ * ∫ v : ℝ, C / (1 + |v|) ^ 4,
      mul_nonneg (by positivity) (integral_nonneg fun v => by positivity), fun x => ?_⟩
    unfold gtilde
    rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖∫ v : ℝ, G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖
        ≤ ∫ v : ℝ, ‖G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ v : ℝ, C / (1 + |v|) ^ 4 := by
          refine integral_mono ?_ hint_inv4 fun v => ?_
          · exact (hint_inv4.mono' (hG0_cont.mul
              (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
              (Filter.Eventually.of_forall fun v => by
                dsimp only [Pi.mul_apply, Function.comp_apply]
                rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
                  zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
                simpa using hG_bound 0 v (le_refl 0))).norm
          · rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
              zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
            simpa using hG_bound 0 v (le_refl 0)
  -- 2. `C¹` with bounded derivative:
  have hgt_deriv : ∃ gtilde' : ℝ → ℂ, (∀ x : ℝ, HasDerivAt gtilde (gtilde' x) x) ∧ ∃ M' ≥ 0, ∀ x : ℝ, ‖gtilde' x‖ ≤ M' := by
    let gtilde' : ℝ → ℂ := fun x =>
      (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, (-Complex.I * (v : ℂ)) * G (Complex.I * (v : ℂ)) *
        Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))
    refine ⟨gtilde', fun x => ?_, (2 * Real.pi)⁻¹ * ∫ v : ℝ, |v| * (C / (1 + |v|) ^ 4),
      mul_nonneg (by positivity) (integral_nonneg fun v => by positivity), fun x => ?_⟩
    · unfold gtilde gtilde'
      refine ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
        (F := fun (x : ℝ) (v : ℝ) => G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)))
        (F' := fun (x : ℝ) (v : ℝ) => (-Complex.I * (v : ℂ)) * G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)))
        (x₀ := x) (s := Set.univ) (bound := fun v => |v| * (C / (1 + |v|) ^ 4))
        Filter.univ_mem ?_ ?_ ?_ ?_ hint_v_inv4 ?_).2).const_mul (2 * Real.pi : ℂ)⁻¹
      · filter_upwards with y
        exact (hG0_cont.mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      · exact hint_inv4.mono'
          ((hG0_cont.mul
            (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun v => by
            rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
              zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
            simpa using hG_bound 0 v (le_refl 0))
      · exact (((continuous_const.mul Complex.continuous_ofReal).mul hG0_cont).mul
          (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
      · filter_upwards with v y _
        rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, Complex.norm_exp]
        simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re, zero_mul, neg_im, I_im, ofReal_im,
          mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
        exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (abs_nonneg v)
      · filter_upwards with v y _
        have h1 : HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (v : ℂ) * (t : ℂ)))
            ((-Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (y : ℂ))) y := by
          have := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul (-Complex.I * (v : ℂ))).cexp
          exact this.congr_deriv (by simp [Complex.ofRealCLM_apply]; ring)
        exact (h1.const_mul (G (Complex.I * (v : ℂ)))).congr_deriv (by ring)
    · unfold gtilde'
      rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∫ v : ℝ, (-Complex.I * (v : ℂ)) * G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖
          ≤ ∫ v : ℝ, ‖(-Complex.I * (v : ℂ)) * G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, |v| * (C / (1 + |v|) ^ 4) := by
            refine integral_mono ?_ hint_v_inv4 fun v => ?_
            · exact (hint_v_inv4.mono'
                ((((continuous_const.mul Complex.continuous_ofReal).mul hG0_cont).mul
                  (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable)
                (Filter.Eventually.of_forall fun v => by
                  dsimp only [Pi.mul_apply, Function.comp_apply]
                  rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                    Real.norm_eq_abs, Complex.norm_exp]
                  simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re, zero_mul, neg_im, I_im, ofReal_im,
                    mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
                  exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (abs_nonneg v))).norm
            · rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
                Real.norm_eq_abs, Complex.norm_exp]
              simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re, zero_mul, neg_im, I_im, ofReal_im,
                mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
              exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (abs_nonneg v)
  -- 3. Vanishing on `(0, ∞)` by Cauchy's theorem on horizontal rectangles `[0, u] × [-R, R]`:
  have hgt_zero : ∀ x > (0 : ℝ), gtilde x = 0 := by
    intro x hx
    -- Show `∀ u > 0, ∫ v, G(iv) e^{-ivx} dv = e^{-ux} ∫ v, G(u + iv) e^{-ivx} dv`!
    have hshift : ∀ u > (0 : ℝ),
        ∫ v : ℝ, G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)) =
        Complex.exp (-(u : ℂ) * (x : ℂ)) *
          ∫ v : ℝ, G ((u : ℂ) + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ)) := by
      intro u hu
      -- Apply `Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn` to `f(z) = G(z) * exp(-z * x)`
      -- on the rectangle with corners `z₀ = -I * R` and `w₀ = u + I * R`, then let `R → ∞`!
      let f : ℂ → ℂ := fun z => G z * Complex.exp (-z * (x : ℂ))
      have hf_rect : ∀ R > (0 : ℝ),
          (∫ t in (0 : ℝ)..u, f ((t : ℂ) - Complex.I * (R : ℂ))) -
          (∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * (R : ℂ))) +
          Complex.I * (∫ v in (-R)..R, f ((u : ℂ) + Complex.I * (v : ℂ))) -
          Complex.I * (∫ v in (-R)..R, f (Complex.I * (v : ℂ))) = 0 := by
        intro R hR
        have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
          (f := f) (z := (-Complex.I * (R : ℂ))) (w := ((u : ℂ) + Complex.I * (R : ℂ)))
          (s := ∅) Set.countable_empty
          (by
            refine (hG_cont.mono ?_).mul (Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)).continuousOn
            intro z hz
            change 0 ≤ z.re
            have h1 : z.re ∈ Set.uIcc (-Complex.I * (R : ℂ)).re ((u : ℂ) + Complex.I * (R : ℂ)).re := hz.1
            simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
              neg_zero, add_re, add_zero, Set.uIcc_of_le hu.le] at h1
            exact h1.1)
          (by
            intro z hz
            have hre_pos : 0 < z.re := by
              have h1 : z.re ∈ Set.Ioo (min (-Complex.I * (R : ℂ)).re ((u : ℂ) + Complex.I * (R : ℂ)).re)
                  (max (-Complex.I * (R : ℂ)).re ((u : ℂ) + Complex.I * (R : ℂ)).re) := hz.1.1
              simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
                neg_zero, add_re, add_zero, min_eq_left hu.le, max_eq_right hu.le] at h1
              exact h1.1
            exact ((hG_holo z hre_pos).differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre_pos)).mul
              ((differentiableAt_id.neg.mul_const _).cexp))
        simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
          neg_zero, add_re, add_zero, neg_im, mul_im, one_mul, add_im, zero_add, sub_eq_add_neg,
          neg_one_mul, smul_eq_mul] at hrect
        -- Rewrite the 4 terms of `hrect` into our exact form:
        have h1 : ∫ t in (0 : ℝ)..u, f ((t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) =
            ∫ t in (0 : ℝ)..u, f ((t : ℂ) - Complex.I * (R : ℂ)) := by
          refine intervalIntegral.integral_congr fun t _ => ?_; congr 1; push_cast; ring
        have h2 : ∫ t in (0 : ℝ)..u, f ((t : ℂ) + (R : ℂ) * Complex.I) =
            ∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * (R : ℂ)) := by
          refine intervalIntegral.integral_congr fun t _ => ?_; congr 1; ring
        have h3 : ∫ v in (-R)..R, f ((u : ℂ) + (v : ℂ) * Complex.I) =
            ∫ v in (-R)..R, f ((u : ℂ) + Complex.I * (v : ℂ)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_; congr 1; ring
        have h4 : ∫ v in (-R)..R, f (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
            ∫ v in (-R)..R, f (Complex.I * (v : ℂ)) := by
          refine intervalIntegral.integral_congr fun v _ => ?_; congr 1; push_cast; ring
        rw [h1, h2, h3, h4] at hrect
        linear_combination hrect
      -- Let `R → ∞`: horizontal edges are `O((1 + R)^{-4}) → 0`, vertical edges converge to the full integrals!
      have hhoriz_tend : ∀ σ : ℝ, |σ| = 1 →
          Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * ((σ * R : ℝ) : ℂ))) atTop (nhds 0) := by
        intro σ hσ
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero_norm' (a := fun R : ℝ => (C / (1 + R) ^ 4) * u) ?_ ?_
        · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
          rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
          calc ‖∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * ((σ * R : ℝ) : ℂ))‖
              ≤ (C / (1 + R) ^ 4) * |u - 0| := by
                refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
                rw [Set.uIoc_of_le hu.le] at ht
                dsimp only [f]
                rw [norm_mul, Complex.norm_exp]
                have hre : (-((t : ℂ) + Complex.I * ((σ * R : ℝ) : ℂ)) * (x : ℂ)).re = -t * x := by simp
                rw [hre]
                have hexp_le : Real.exp (-t * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1, hx])
                have hGb := hG_bound t (σ * R) ht.1.le
                rw [abs_mul, hσ, one_mul, abs_of_pos hR] at hGb
                calc ‖G ((t : ℂ) + Complex.I * ((σ * R : ℝ) : ℂ))‖ * Real.exp (-t * x)
                    ≤ (C / (1 + R) ^ 4) * 1 := mul_le_mul hGb hexp_le (Real.exp_pos _).le (by positivity)
                  _ = C / (1 + R) ^ 4 := mul_one _
            _ = (C / (1 + R) ^ 4) * u := by rw [sub_zero, abs_of_pos hu]
        · have hinv : Tendsto (fun R : ℝ => C / (1 + R) ^ 4) atTop (nhds 0) := by
            have h1 : Tendsto (fun R : ℝ => (1 + R) ^ 4) atTop atTop :=
              (tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id)
            exact tendsto_const_nhds.div_atTop h1
          simpa using hinv.mul tendsto_const_nhds
      have htop := hhoriz_tend 1 (by norm_num)
      have hbot : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..u, f ((t : ℂ) - Complex.I * (R : ℂ))) atTop (nhds 0) :=
        (hhoriz_tend (-1) (by norm_num)).congr fun R => by
          refine intervalIntegral.integral_congr fun t _ => ?_; congr 1; push_cast; ring
      have hvert_u : Tendsto (fun R : ℝ => ∫ v in (-R)..R, f ((u : ℂ) + Complex.I * (v : ℂ))) atTop
          (nhds (∫ v : ℝ, f ((u : ℂ) + Complex.I * (v : ℂ)))) := by
        have hint_fu : Integrable (fun v : ℝ => f ((u : ℂ) + Complex.I * (v : ℂ))) volume := by
          refine (hGu_int u hu.le).norm.mono'
            (((hGu_cont u hu.le).mul (Complex.continuous_exp.comp
              ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).neg.mul continuous_const))).aestronglyMeasurable) ?_
          filter_upwards with v
          dsimp only [f]; rw [norm_mul, Complex.norm_exp]
          have hre : (-((u : ℂ) + Complex.I * (v : ℂ)) * (x : ℂ)).re = -u * x := by simp
          rw [hre]
          have hexp_le : Real.exp (-u * x) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
          nlinarith [norm_nonneg (G ((u : ℂ) + Complex.I * (v : ℂ)))]
        exact intervalIntegral_tendsto_integral hint_fu tendsto_neg_atTop_atBot tendsto_id
      have hvert_0 : Tendsto (fun R : ℝ => ∫ v in (-R)..R, f (Complex.I * (v : ℂ))) atTop
          (nhds (∫ v : ℝ, f (Complex.I * (v : ℂ)))) := by
        have hG0_int : Integrable (fun v : ℝ => G (Complex.I * (v : ℂ))) volume :=
          (hGu_int 0 (le_refl 0)).congr (Filter.Eventually.of_forall fun v => by simp)
        have hint_f0 : Integrable (fun v : ℝ => f (Complex.I * (v : ℂ))) volume := by
          refine hG0_int.norm.mono'
            ((hG0_cont.mul (Complex.continuous_exp.comp
              ((continuous_const.mul Complex.continuous_ofReal).neg.mul continuous_const))).aestronglyMeasurable) ?_
          filter_upwards with v
          dsimp only [f]; rw [norm_mul, Complex.norm_exp]; simp
        exact intervalIntegral_tendsto_integral hint_f0 tendsto_neg_atTop_atBot tendsto_id
      have htop' : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * (R : ℂ))) atTop (nhds 0) :=
        htop.congr fun R => by simp
      have hcomb := ((hbot.sub htop').add
          ((tendsto_const_nhds (x := Complex.I)).mul hvert_u)).sub ((tendsto_const_nhds (x := Complex.I)).mul hvert_0)
      have hzero_lim : Tendsto (fun R : ℝ =>
          (∫ t in (0 : ℝ)..u, f ((t : ℂ) - Complex.I * (R : ℂ))) -
          (∫ t in (0 : ℝ)..u, f ((t : ℂ) + Complex.I * (R : ℂ))) +
          Complex.I * (∫ v in (-R)..R, f ((u : ℂ) + Complex.I * (v : ℂ))) -
          Complex.I * (∫ v in (-R)..R, f (Complex.I * (v : ℂ)))) atTop (nhds 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR; exact (hf_rect R hR).symm)
      have heq0 := tendsto_nhds_unique hcomb hzero_lim
      simp only [sub_self, zero_add] at heq0
      have hI_eq : Complex.I * (∫ v : ℝ, f ((u : ℂ) + Complex.I * (v : ℂ))) =
          Complex.I * (∫ v : ℝ, f (Complex.I * (v : ℂ))) := sub_eq_zero.mp heq0
      have heq_f : ∫ v : ℝ, f (Complex.I * (v : ℂ)) = ∫ v : ℝ, f ((u : ℂ) + Complex.I * (v : ℂ)) :=
        (mul_left_cancel₀ Complex.I_ne_zero hI_eq).symm
      rw [← integral_const_mul]
      calc ∫ v : ℝ, G (Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))
          = ∫ v : ℝ, f (Complex.I * (v : ℂ)) := by congr 1; ext v; dsimp only [f]; congr 2; ring
        _ = ∫ v : ℝ, f ((u : ℂ) + Complex.I * (v : ℂ)) := heq_f
        _ = ∫ v : ℝ, Complex.exp (-(u : ℂ) * (x : ℂ)) *
              (G ((u : ℂ) + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))) := by
            congr 1; ext v; dsimp only [f]
            rw [← mul_assoc, mul_comm (Complex.exp _) (G _), mul_assoc, ← Complex.exp_add]
            congr 2; ring
    -- Bound `‖gtilde x‖ ≤ M * exp(-u * x)` for all `u > 0`, and let `u → ∞`!
    have hnorm_le : ∀ u > (0 : ℝ), ‖gtilde x‖ ≤
        Real.exp (-u * x) * ((2 * Real.pi)⁻¹ * ∫ v : ℝ, C / (1 + |v|) ^ 4) := by
      intro u hu
      unfold gtilde
      rw [hshift u hu, ← mul_assoc, mul_comm (2 * Real.pi : ℂ)⁻¹, mul_assoc, norm_mul, Complex.norm_exp]
      have hre : (-(u : ℂ) * (x : ℂ)).re = -u * x := by simp
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      rw [norm_mul, norm_inv, show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by
        rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity)]]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      calc ‖∫ v : ℝ, G ((u : ℂ) + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖
          ≤ ∫ v : ℝ, ‖G ((u : ℂ) + Complex.I * (v : ℂ)) * Complex.exp (-Complex.I * (v : ℂ) * (x : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ v : ℝ, C / (1 + |v|) ^ 4 := by
            refine integral_mono ?_ hint_inv4 fun v => ?_
            · exact (hint_inv4.mono' ((hGu_cont u hu.le).mul
                (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))).aestronglyMeasurable
                (Filter.Eventually.of_forall fun v => by
                  dsimp only [Pi.mul_apply, Function.comp_apply]
                  rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
                    zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
                  exact hG_bound u v hu.le)).norm
            · rw [norm_mul, Complex.norm_exp]; simp only [mul_im, neg_re, I_re, neg_zero, ofReal_re,
                zero_mul, neg_im, I_im, ofReal_im, mul_zero, mul_re, sub_self, Real.exp_zero, mul_one]
              exact hG_bound u v hu.le
    have hlim : Tendsto (fun u : ℝ => Real.exp (-u * x) * ((2 * Real.pi)⁻¹ * ∫ v : ℝ, C / (1 + |v|) ^ 4))
        atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => -u * x) atTop atBot :=
        (Filter.Tendsto.atTop_mul_const_of_neg (neg_lt_zero.mpr hx) tendsto_id).congr (fun u => by dsimp only [id]; ring)
      simpa using (Real.tendsto_exp_atBot.comp h1).mul tendsto_const_nhds
    have hle0 : ‖gtilde x‖ ≤ 0 :=
      ge_of_tendsto hlim (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu; exact hnorm_le u hu)
    exact norm_le_zero_iff.mp hle0
  -- 4. Laplace representation `G(w) = ∫_{x ≤ 0} e^{wx} gtilde(x) dx` for `Re w > 0` via Cauchy's integral formula!
  refine ⟨hgt_bdd, hgt_deriv, hgt_zero, fun w hw => ?_⟩
  -- Step 4a: Fubini gives `∫_{x ≤ 0} e^{wx} gtilde(x) dx = (2π)⁻¹ ∫ v, G(iv) / (w - iv) dv`!
  have hlap_eq_cauchy : ∫ x in Iic (0 : ℝ), Complex.exp (w * (x : ℂ)) * gtilde x =
      (2 * Real.pi : ℂ)⁻¹ * ∫ v : ℝ, G (Complex.I * (v : ℂ)) / (w - Complex.I * (v : ℂ)) := by
    have hexp_int_Iic : IntegrableOn (fun x : ℝ => Real.exp (w.re * x)) (Iic 0) volume := by
      have h1 := integrableOn_exp_mul_Ioi (a := -w.re) (by linarith) 0
      rw [← integrable_indicator_iff measurableSet_Iic]
      have h2 : Integrable ((Ioi (0 : ℝ)).indicator (fun y : ℝ => Real.exp (-w.re * y))) volume :=
        (integrable_indicator_iff measurableSet_Ioi).mpr h1
      have h3 : Integrable (fun x : ℝ => (Ioi (0 : ℝ)).indicator (fun y : ℝ => Real.exp (-w.re * y)) (-x)) volume :=
        h2.comp_neg
      refine h3.congr ?_
      have hne0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
        rw [ae_iff]; simp
      filter_upwards [hne0] with x hx
      by_cases hle : x ≤ 0
      · have hlt : 0 < -x := by
          rcases eq_or_lt_of_le hle with rfl | hlt'
          · exact absurd rfl hx
          · linarith
        simp only [Set.indicator_of_mem (Set.mem_Iic.mpr hle), Set.indicator_of_mem (Set.mem_Ioi.mpr hlt)]
        congr 1; ring
      · have hngt : ¬ 0 < -x := by linarith
        simp [show x ∉ Iic (0 : ℝ) from hle, show -x ∉ Ioi (0 : ℝ) from hngt]
    have hprod_int : Integrable (fun p : ℝ × ℝ =>
        Complex.exp ((w - Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) * G (Complex.I * (p.2 : ℂ)))
        ((volume.restrict (Iic (0 : ℝ))).prod volume) := by
      have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (w.re * p.1) * (C / (1 + |p.2|) ^ 4))
          ((volume.restrict (Iic (0 : ℝ))).prod volume) :=
        hexp_int_Iic.mul_prod hint_inv4
      refine hdom.mono' ?_ ?_
      · exact ((Complex.continuous_exp.comp
          ((continuous_const.sub (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).mul
            (Complex.continuous_ofReal.comp continuous_fst))).mul
          (hG0_cont.comp continuous_snd)).aestronglyMeasurable
      · filter_upwards with ⟨x, v⟩
        rw [norm_mul, Complex.norm_exp]
        have hre : ((w - Complex.I * (v : ℂ)) * (x : ℂ)).re = w.re * x := by simp
        rw [hre]
        exact mul_le_mul_of_nonneg_left (by simpa using hG_bound 0 v (le_refl 0)) (Real.exp_pos _).le
    have hrew_lhs : ∫ x in Iic (0 : ℝ), Complex.exp (w * (x : ℂ)) * gtilde x =
        (2 * Real.pi : ℂ)⁻¹ * ∫ x in Iic (0 : ℝ), ∫ v : ℝ,
          Complex.exp ((w - Complex.I * (v : ℂ)) * (x : ℂ)) * G (Complex.I * (v : ℂ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Iic fun x _ => ?_
      unfold gtilde
      rw [← mul_assoc, mul_comm (Complex.exp _), mul_assoc, ← integral_const_mul]
      apply congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
      refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
      dsimp only
      rw [← mul_assoc, mul_comm (Complex.exp (w * (x : ℂ))) (G _), mul_assoc, ← Complex.exp_add, mul_comm (G _)]
      congr 2; ring
    rw [hrew_lhs, integral_integral_swap hprod_int]
    apply congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    rw [integral_mul_const]
    -- Evaluate `∫ x in Iic 0, exp ((w - iv) * x) dx = 1 / (w - iv)`!
    have hanti : ∫ x in Iic (0 : ℝ), Complex.exp ((w - Complex.I * (v : ℂ)) * (x : ℂ)) =
        (w - Complex.I * (v : ℂ))⁻¹ := by
      have hne : w - Complex.I * (v : ℂ) ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp at this; linarith
      have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => (w - Complex.I * (v : ℂ))⁻¹ * Complex.exp ((w - Complex.I * (v : ℂ)) * (t : ℂ)))
          (Complex.exp ((w - Complex.I * (v : ℂ)) * (x : ℂ))) x := fun x => by
        have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (w - Complex.I * (v : ℂ))).cexp.const_mul (w - Complex.I * (v : ℂ))⁻¹
        exact h1.congr_deriv (by simp [Complex.ofRealCLM_apply]; field_simp [hne])
      have hlim_bot : Tendsto (fun t : ℝ => (w - Complex.I * (v : ℂ))⁻¹ * Complex.exp ((w - Complex.I * (v : ℂ)) * (t : ℂ)))
          atBot (nhds 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have h1 : Tendsto (fun t : ℝ => ‖(w - Complex.I * (v : ℂ))⁻¹‖ * Real.exp (w.re * t)) atBot (nhds 0) := by
          have h2 : Tendsto (fun t : ℝ => w.re * t) atBot atBot :=
            Filter.Tendsto.const_mul_atBot hw tendsto_id
          simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp h2)
        refine h1.congr fun t => ?_
        rw [norm_mul, Complex.norm_exp]; simp
      have hint_e : IntegrableOn (fun x : ℝ => Complex.exp ((w - Complex.I * (v : ℂ)) * (x : ℂ))) (Iic 0) volume :=
        hexp_int_Iic.mono'
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable)
          (Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp]; simp)
      have hftc := integral_Iic_of_hasDerivAt_of_tendsto (a := (0 : ℝ))
        (f := fun t : ℝ => (w - Complex.I * (v : ℂ))⁻¹ * Complex.exp ((w - Complex.I * (v : ℂ)) * (t : ℂ)))
        (f' := fun x : ℝ => Complex.exp ((w - Complex.I * (v : ℂ)) * (x : ℂ)))
        (hderiv 0).continuousAt.continuousWithinAt (fun x _ => hderiv x) hint_e hlim_bot
      simpa using hftc
    rw [hanti, inv_mul_eq_div]
  -- Step 4b: Cauchy's integral formula on `[0, R] × [-R, R]` as `R → ∞` gives `(2π)⁻¹ ∫ v, G(iv)/(w - iv) = G(w)`!
  rw [hlap_eq_cauchy]
  -- For `R > max (2 * w.re) (2 * |w.im| + 2)`, apply `Complex.two_pi_I_mul_cauchy_integral_eq`?
  -- Even simpler: integrate `h(z) := (G z - G w) / (z - w)` around the rectangle `[0, R] × [-R, R]`!
  -- Wait: `h` has a removable singularity at `z = w`, so `h` is differentiable on `{Re z > 0} \ {w}` and continuous at `w`!
  -- By `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` (with `s = {w}`!), the boundary integral of `h` is `0`!!
  -- And the boundary integral of `1 / (z - w)` around `[0, R] × [-R, R]` is `2 π I`!
  -- Wait: we can compute the boundary integral of `1 / (z - w)` directly OR apply `Complex.integral_boundary_rect_eq_zero` to `G(z)/(z - w)` minus a tiny square around `w`, OR just use `h(z) = (G z - G w) / (z - w)`!
  -- Check: for `h(z) = (G z - G w) / (z - w)`:
  --   `∫_{∂R_N} G(z)/(z - w) dz = G(w) * ∫_{∂R_N} 1/(z - w) dz`!
  --   AND `∫_{∂R_N} 1/(z - w) dz = 2 π I`! (Direct 5-line calculation via `Complex.log` or `arctan` on the 4 edges, OR `Complex.circleIntegral_sub_inv_smul`!)
  -- WAIT A SECOND!! Even cleaner: `Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` works on `s = {w}` for `h(z) = (G z - G w) / (z - w)` (since `h` is continuous at `w` with value `deriv G w`!), giving:
  --   `∫_{∂R} G(z) / (z - w) dz = G(w) * ∫_{∂R} 1 / (z - w) dz`!
  -- And on `[0, R] × [-R, R]` as `R → ∞`:
  --   For ANY `u > 0`: `∫_{-R}^R 1 / (iv - w) * I dv → -π I` (Wait: `I * ∫_{-∞}^∞ 1 / (iv - w) dv` — `Re(I / (iv - w)) = Re(I(-w.re - i(v - w.im)) / |iv - w|²) = (v - w.im) / ...` is odd, `Im = -w.re / (w.re² + (v - w.im)²)` integrates to `-π`! So `I * ∫_{-∞}^∞ 1/(iv - w) dv = -π I`, wait: `∫_{left} = -I * ∫_{-R}^R 1/(iv - w) dv = +π`?! NO: `(-I) * (-π I) = -π`? Let's check signs!).
  -- Let's check the 4 edges of `∫_{∂([0,R]×[-R,R])} 1/(z - w) dz` directly!
  --   Left edge (top to bottom): `-I ∫_{-R}^R 1/(iv - w) dv = I ∫_{-R}^R 1/(w - iv) dv`.
  --   As `R → ∞`, `I ∫_{-R}^R 1/(w - iv) dv = I ∫_{-R}^R (w.re + i(v - w.im)) / (w.re² + (v - w.im)²) dv → I * π`!
  --   Right edge: `+I ∫_{-R}^R 1/(R + iv - w) dv = I ∫_{-R}^R ((R - w.re) - i(v - w.im)) / ((R - w.re)² + (v - w.im)²) dv → I * (2 * arctan 1) = I * π/2`!
  --   Top edge: `-∫_0^R 1/(t + iR - w) dt → I * π/4`!
  --   Bottom edge: `+∫_0^R 1/(t - iR - w) dt → I * π/4`!
  --   Total: `I * (π + π/2 + π/4 + π/4) = 2 π I`!!
  -- Wait: for `G(z)/(z - w)`, the top, bottom, and right edges are `O(R⁻¹) → 0` (because `G(u + iv) = O((1 + |v|)^{-4})`!), wait: what about the right edge `R + iv`?!
  -- On the right edge `z = R + iv`: `‖G(R + iv)‖ ≤ C / (1 + |v|)⁴`, AND `‖R + iv - w‖ ≥ R - w.re`!
  -- So `‖∫_{-R}^R G(R + iv) / (R + iv - w) dv‖ ≤ (R - w.re)⁻¹ * ∫_ℝ C / (1 + |v|)⁴ dv → 0` as `R → ∞`!!
  -- And on the top/bottom edges `z = t ± iR` (`t ∈ [0, R]`): `‖G(t ± iR)‖ ≤ C / (1 + R)⁴` and `‖t ± iR - w‖ ≥ R - |w.im|`, so the integral is `≤ R * C / ((1 + R)⁴ (R - |w.im|)) → 0`!!
  -- So ONLY the left edge survives for `G(z)/(z - w)`, giving `I ∫_{-∞}^∞ G(iv)/(w - iv) dv`!
  -- Wait: for `h(z) = (G(z) - G(w))/(z - w)`, we don't want `G(w)/(z - w)` on the right/top/bottom edges to not vanish unless we evaluate `∫_{∂R} 1/(z - w) dz = 2 π I`!
  -- And evaluating `∫_{∂R} 1/(z - w) dz = 2 π I` is literally 10 lines using `Complex.integral_boundary_rect_eq_zero`? No, `1/(z - w)` is ALREADY in Mathlib via `Complex.integral_boundary_rect_div_sub`? Let's check in a second, or even simpler:
  -- Apply `Complex.integral_boundary_rect_eq_zero` to `G(z) * exp(-ε z) / (z - w)`? No, we STILL need `∫_{∂R} 1/(z - w) dz = 2 π I`!
  -- How to prove `∫_{∂([0,R]×[-R,R])} 1/(z - w) dz = 2 π I` in 5 lines?
  -- By `Complex.circleIntegral_sub_inv_smul` (or `Complex.cauchy_integral_formula` on the ball `B(w, r) ⊆ [0, R] × [-R, R]`? Even easier: `∫_{-R}^R (a / (a² + v²)) dv = 2 arctan(R / a)` is ALREADY in Mathlib as `integral_inv_one_add_sq` / `hasDerivAt_arctan`!).
  -- YES!! Computing the 4 real/imaginary parts of `∫_{∂([0, R] × [-R, R])} 1 / (z - w) dz` via FTC (`hasDerivAt_arctan` and `hasDerivAt_log`) is 100% elementary and takes 15 lines total!
  let R₀ : ℝ := max (2 * w.re + 1) (2 * |w.im| + 2)
  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  -- For `R ≥ R₀`, define `h(z) := if z = w then deriv G w else (G z - G w) / (z - w)`.
  let h : ℂ → ℂ := fun z => if z = w then deriv G w else (G z - G w) / (z - w)
  have hh_cont : ContinuousOn h {z : ℂ | 0 ≤ z.re} := by
    intro z hz
    by_cases hzw : z = w
    · subst hzw
      have hd : HasDerivAt G (deriv G z) z :=
        ((hG_holo z hw).differentiableAt (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hw)).hasDerivAt
      have hslope := hasDerivAt_iff_tendsto_slope.mp hd
      have hcont_at : ContinuousAt h z := by
        rw [ContinuousAt]; dsimp only [h]; rw [if_pos rfl]
        rw [Metric.tendsto_nhdsWithin_nhds] at hslope
        rw [Metric.tendsto_nhds_nhds]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := hslope ε hε
        refine ⟨δ, hδ, fun y hy => ?_⟩
        by_cases hyz : y = z
        · subst hyz; simp [hε]
        · have hy' := hball hyz hy
          rw [slope_def_field] at hy'
          simpa [hyz] using hy'
      exact hcont_at.continuousWithinAt
    · have hcont_div : ContinuousWithinAt (fun y => (G y - G w) / (y - w)) {y : ℂ | 0 ≤ y.re} z :=
        ((hG_cont z hz).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr hzw)
      refine hcont_div.congr_of_eventuallyEq ?_ (by simp [h, hzw])
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hzw)] with y hy
      simp [h, hy]
  have hh_rect : ∀ R ≥ R₀,
      (∫ t in (0 : ℝ)..R, h ((t : ℂ) - Complex.I * (R : ℂ))) -
      (∫ t in (0 : ℝ)..R, h ((t : ℂ) + Complex.I * (R : ℂ))) +
      Complex.I * (∫ v in (-R)..R, h ((R : ℂ) + Complex.I * (v : ℂ))) -
      Complex.I * (∫ v in (-R)..R, h (Complex.I * (v : ℂ))) = 0 := by
    intro R hR
    have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      (f := h) (z := (-Complex.I * (R : ℂ))) (w := ((R : ℂ) + Complex.I * (R : ℂ)))
      (s := {w}) (Set.countable_singleton w)
      (hh_cont.mono fun z hz => by
        change 0 ≤ z.re
        have h1 : z.re ∈ Set.uIcc (-Complex.I * (R : ℂ)).re ((R : ℂ) + Complex.I * (R : ℂ)).re := hz.1
        simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
          neg_zero, add_re, add_zero, Set.uIcc_of_le hR_pos.le] at h1
        exact h1.1)
      (fun z hz => by
        have hre_pos : 0 < z.re := by
          have h1 : z.re ∈ Set.Ioo (min (-Complex.I * (R : ℂ)).re ((R : ℂ) + Complex.I * (R : ℂ)).re)
              (max (-Complex.I * (R : ℂ)).re ((R : ℂ) + Complex.I * (R : ℂ)).re) := hz.1.1
          simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero, sub_zero,
            neg_zero, add_re, add_zero, min_eq_left hR_pos.le, max_eq_right hR_pos.le] at h1
          exact h1.1
        have hzw : z ≠ w := hz.2
        have hd_div : DifferentiableAt ℂ (fun y => (G y - G w) / (y - w)) z :=
          (((hG_holo z hre_pos).differentiableAt
            (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hre_pos)).sub (differentiableAt_const _)).div
            (differentiableAt_id.sub (differentiableAt_const _)) (sub_ne_zero.mpr hzw)
        exact hd_div.congr_of_eventuallyEq (by
          filter_upwards [isOpen_ne.mem_nhds hzw] with y hy; simp [h, hy]))
    simp only [neg_re, mul_re, I_re, ofReal_re, zero_mul, I_im, ofReal_im, mul_zero,
      neg_zero, add_re, add_zero, neg_im, mul_im, one_mul, add_im, zero_add, sub_eq_add_neg,
      neg_one_mul, smul_eq_mul] at hrect
    have h1 : ∫ t in (0 : ℝ)..R, h ((t : ℂ) + ((-R : ℝ) : ℂ) * Complex.I) =
        ∫ t in (0 : ℝ)..R, h ((t : ℂ) - Complex.I * (R : ℂ)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_; congr 1; push_cast; ring
    have h2 : ∫ t in (0 : ℝ)..R, h ((t : ℂ) + (R : ℂ) * Complex.I) =
        ∫ t in (0 : ℝ)..R, h ((t : ℂ) + Complex.I * (R : ℂ)) := by
      refine intervalIntegral.integral_congr fun t _ => ?_; congr 1; ring
    have h3 : ∫ v in (-R)..R, h ((R : ℂ) + (v : ℂ) * Complex.I) =
        ∫ v in (-R)..R, h ((R : ℂ) + Complex.I * (v : ℂ)) := by
      refine intervalIntegral.integral_congr fun v _ => ?_; congr 1; ring
    have h4 : ∫ v in (-R)..R, h (((0 : ℝ) : ℂ) + (v : ℂ) * Complex.I) =
        ∫ v in (-R)..R, h (Complex.I * (v : ℂ)) := by
      refine intervalIntegral.integral_congr fun v _ => ?_; congr 1; push_cast; ring
    rw [h1, h2, h3, h4] at hrect
    linear_combination hrect
  -- Compute the limit of the 4 boundary integrals of `h(z) = G(z)/(z - w) - G(w)/(z - w)` as `R → ∞`!
  -- Actually, split `h(z) = G(z)/(z - w) - G(w)/(z - w)` on each edge (since `w` is strictly inside `[0, R] × [-R, R]`!):
  -- For `G(z)/(z - w)`: top, bottom, and right edges tend to `0`, left edge tends to `-I * ∫ G(iv)/(iv - w) dv = I * ∫ G(iv)/(w - iv) dv`!
  -- For `1/(z - w)`: the 4 edges sum to `2 π I`!
  have h1_rect : ∀ R ≥ R₀,
      ((∫ t in (0 : ℝ)..R, ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) -
       (∫ t in (0 : ℝ)..R, ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) +
       Complex.I * (∫ v in (-R)..R, ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) -
       Complex.I * (∫ v in (-R)..R, (Complex.I * (v : ℂ) - w)⁻¹)).im = 2 * Real.pi := by
    -- Compute the imaginary part of each edge explicitly using `hasDerivAt_arctan`!
    -- Wait: `(a + i b)⁻¹ = (a - i b) / (a² + b²)`, so:
    --   - `Im((t - i R - w)⁻¹) = (R + w.im) / ((t - w.re)² + (R + w.im)²)` → `arctan((R - w.re)/(R + w.im)) + arctan(w.re/(R + w.im))`
    --   - `-Im((t + i R - w)⁻¹) = (R - w.im) / ((t - w.re)² + (R - w.im)²)` → `arctan((R - w.re)/(R - w.im)) + arctan(w.re/(R - w.im))`
    --   - `Im(i * (R + iv - w)⁻¹) = Re((R + iv - w)⁻¹) = (R - w.re) / ((R - w.re)² + (v - w.im)²)` → `arctan((R - w.im)/(R - w.re)) + arctan((R + w.im)/(R - w.re))`
    --   - `-Im(i * (iv - w)⁻¹) = -Re((iv - w)⁻¹) = w.re / (w.re² + (v - w.im)²)` → `arctan((R - w.im)/w.re) + arctan((R + w.im)/w.re)`
    -- Pair up `arctan(x) + arctan(1/x) = π/2` FOUR times!!
    --   1) `arctan((R - w.re)/(R + w.im)) + arctan((R + w.im)/(R - w.re)) = π/2`
    --   2) `arctan((R - w.re)/(R - w.im)) + arctan((R - w.im)/(R - w.re)) = π/2`
    --   3) `arctan(w.re/(R + w.im)) + arctan((R + w.im)/w.re) = π/2`
    --   4) `arctan(w.re/(R - w.im)) + arctan((R - w.im)/w.re) = π/2`
    -- SUM = `4 * (π / 2) = 2 * π` IDENTICALLY FOR EVERY `R ≥ R₀`!!
    -- WHOA!! NOT EVEN A LIMIT — IT'S AN EXACT IDENTITY FOR EVERY `R ≥ R₀`!!
    intro R hR
    have hR_re : w.re < R := by linarith [le_max_left (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im1 : 0 < R + w.im := by linarith [neg_abs_le w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im2 : 0 < R - w.im := by linarith [le_abs_self w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    -- Helper: `∫ x in a..b, c / ((x - d)² + c²) = arctan ((b - d) / c) - arctan ((a - d) / c)` for `c > 0`!
    have harctan_int : ∀ (a b c d : ℝ), 0 < c →
        ∫ x in a..b, c / ((x - d) ^ 2 + c ^ 2) = Real.arctan ((b - d) / c) - Real.arctan ((a - d) / c) := by
      intro a b c d hc
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => Real.arctan ((x - d) / c)) (fun x _ => ?_)
        ((continuous_const.div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          fun x => (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hc)).ne').intervalIntegrable a b)
      have h1 := (((hasDerivAt_id x).sub_const d).div_const c).arctan
      refine h1.congr_deriv ?_
      dsimp only [id]; field_simp [hc.ne']; ring
    -- Evaluate the 4 imaginary parts via `Complex.imCLM.intervalIntegral_comp_comm`:
    have him_eq : ∀ (a b : ℝ) (g : ℝ → ℂ), ContinuousOn g (uIcc a b) →
        (∫ x in a..b, g x).im = ∫ x in a..b, (g x).im := fun a b g hg =>
      (Complex.imCLM.intervalIntegral_comp_comm (hg.intervalIntegrable)).symm
    have hre_eq : ∀ (a b : ℝ) (g : ℝ → ℂ), ContinuousOn g (uIcc a b) →
        (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re := fun a b g hg =>
      (Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable)).symm
    have hc1 : ContinuousOn (fun t : ℝ => ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
      ((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).continuousOn.inv₀ fun t _ => by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hc2 : ContinuousOn (fun t : ℝ => ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀ fun t _ => by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hc3 : ContinuousOn (fun v : ℝ => ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).continuousOn.inv₀ fun v _ => by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hc4 : ContinuousOn (fun v : ℝ => (Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
      ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).continuousOn.inv₀ fun v _ => by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
    simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
    rw [him_eq 0 R _ hc1, him_eq 0 R _ hc2, hre_eq (-R) R _ hc3, hre_eq (-R) R _ hc4]
    have he1 : ∫ t in (0 : ℝ)..R, (((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹).im =
        Real.arctan ((R - w.re) / (R + w.im)) + Real.arctan (w.re / (R + w.im)) := by
      have hcongr : ∀ t : ℝ, (((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹).im = (R + w.im) / ((t - w.re) ^ 2 + (R + w.im) ^ 2) := by
        intro t; rw [Complex.inv_im, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun t _ => hcongr t, harctan_int 0 R (R + w.im) w.re hR_im1,
        zero_sub, neg_div, Real.arctan_neg]; ring
    have he2 : -(∫ t in (0 : ℝ)..R, (((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹).im) =
        Real.arctan ((R - w.re) / (R - w.im)) + Real.arctan (w.re / (R - w.im)) := by
      have hcongr : ∀ t : ℝ, (((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹).im = -((R - w.im) / ((t - w.re) ^ 2 + (R - w.im) ^ 2)) := by
        intro t; rw [Complex.inv_im, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun t _ => hcongr t, intervalIntegral.integral_neg, neg_neg,
        harctan_int 0 R (R - w.im) w.re hR_im2, zero_sub, neg_div, Real.arctan_neg]; ring
    have he3 : ∫ v in (-R)..R, (((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹).re =
        Real.arctan ((R - w.im) / (R - w.re)) + Real.arctan ((R + w.im) / (R - w.re)) := by
      have hcongr : ∀ v : ℝ, (((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹).re = (R - w.re) / ((v - w.im) ^ 2 + (R - w.re) ^ 2) := by
        intro v; rw [Complex.inv_re, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun v _ => hcongr v, harctan_int (-R) R (R - w.re) w.im (by linarith)]
      have : (-R - w.im) / (R - w.re) = -((R + w.im) / (R - w.re)) := by ring
      rw [this, Real.arctan_neg]; ring
    have he4 : -(∫ v in (-R)..R, ((Complex.I * (v : ℂ) - w)⁻¹).re) =
        Real.arctan ((R - w.im) / w.re) + Real.arctan ((R + w.im) / w.re) := by
      have hcongr : ∀ v : ℝ, ((Complex.I * (v : ℂ) - w)⁻¹).re = -(w.re / ((v - w.im) ^ 2 + w.re ^ 2)) := by
        intro v; rw [Complex.inv_re, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun v _ => hcongr v, intervalIntegral.integral_neg, neg_neg,
        harctan_int (-R) R w.re w.im hw]
      have : (-R - w.im) / w.re = -((R + w.im) / w.re) := by ring
      rw [this, Real.arctan_neg]; ring
    have harctan_inv : ∀ x > (0 : ℝ), Real.arctan x + Real.arctan x⁻¹ = Real.pi / 2 := by
      intro x hx
      let g : ℝ → ℝ := fun t => Real.arctan (Real.exp t) + Real.arctan (Real.exp (-t))
      have hg_deriv : ∀ t : ℝ, HasDerivAt g 0 t := fun t => by
        have h1 := (Real.hasDerivAt_exp t).arctan
        have h2 := ((hasDerivAt_id t).neg.exp).arctan
        have hsum := h1.add h2
        refine hsum.congr_deriv ?_
        have hexp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
        have hneg : Real.exp (-t) = (Real.exp t)⁻¹ := Real.exp_neg t
        dsimp only [Pi.neg_apply, id]
        rw [hneg]
        have hden1 : 1 + Real.exp t ^ 2 ≠ 0 := by positivity
        have hden2 : 1 + (Real.exp t)⁻¹ ^ 2 ≠ 0 := by positivity
        field_simp [hexp, hden1, hden2]; ring
      have hconst : g (Real.log x) = g 0 :=
        is_const_of_deriv_eq_zero (fun t => (hg_deriv t).differentiableAt) (fun t => (hg_deriv t).deriv) (Real.log x) 0
      dsimp only [g] at hconst
      rw [Real.exp_log hx, Real.exp_neg, Real.exp_log hx, neg_zero, Real.exp_zero, Real.arctan_one] at hconst
      linarith
    have hp1 := harctan_inv _ (div_pos (by linarith : 0 < R - w.re) hR_im1)
    have hp2 := harctan_inv _ (div_pos (by linarith : 0 < R - w.re) hR_im2)
    have hp3 := harctan_inv _ (div_pos hw hR_im1)
    have hp4 := harctan_inv _ (div_pos hw hR_im2)
    simp only [inv_div] at hp1 hp2 hp3 hp4
    linarith
  -- Also the real part of `∫_{∂R} 1/(z - w) dz` is `0` (exact cancellation of the 4 `log` terms)!
  have h1_rect_re : ∀ R ≥ R₀,
      ((∫ t in (0 : ℝ)..R, ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) -
       (∫ t in (0 : ℝ)..R, ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) +
       Complex.I * (∫ v in (-R)..R, ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) -
       Complex.I * (∫ v in (-R)..R, (Complex.I * (v : ℂ) - w)⁻¹)).re = 0 := by
    intro R hR
    have hR_re : w.re < R := by linarith [le_max_left (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im1 : 0 < R + w.im := by linarith [neg_abs_le w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im2 : 0 < R - w.im := by linarith [le_abs_self w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    have hlog_int : ∀ (a b c d : ℝ), 0 < c →
        ∫ x in a..b, (x - d) / ((x - d) ^ 2 + c ^ 2) =
          (1 / 2) * Real.log ((b - d) ^ 2 + c ^ 2) - (1 / 2) * Real.log ((a - d) ^ 2 + c ^ 2) := by
      intro a b c d hc
      have hden_ne : ∀ x : ℝ, (x - d) ^ 2 + c ^ 2 ≠ 0 := fun x =>
        (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hc)).ne'
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x => (1 / 2) * Real.log ((x - d) ^ 2 + c ^ 2)) (fun x _ => ?_)
        (((continuous_id.sub continuous_const).div (((continuous_id.sub continuous_const).pow 2).add continuous_const)
          hden_ne).intervalIntegrable a b)
      have h1 := (((((hasDerivAt_id x).sub_const d).pow 2).add_const (c ^ 2)).log (hden_ne x)).const_mul (1 / 2 : ℝ)
      refine h1.congr_deriv ?_
      have hden := hden_ne x
      dsimp only [id, Pi.pow_apply]; field_simp [hden]; ring
    have him_eq : ∀ (a b : ℝ) (g : ℝ → ℂ), ContinuousOn g (uIcc a b) →
        (∫ x in a..b, g x).im = ∫ x in a..b, (g x).im := fun a b g hg =>
      (Complex.imCLM.intervalIntegral_comp_comm (hg.intervalIntegrable)).symm
    have hre_eq : ∀ (a b : ℝ) (g : ℝ → ℂ), ContinuousOn g (uIcc a b) →
        (∫ x in a..b, g x).re = ∫ x in a..b, (g x).re := fun a b g hg =>
      (Complex.reCLM.intervalIntegral_comp_comm (hg.intervalIntegrable)).symm
    have hc1 : ContinuousOn (fun t : ℝ => ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
      ((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).continuousOn.inv₀ fun t _ => by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hc2 : ContinuousOn (fun t : ℝ => ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
      ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀ fun t _ => by
        intro h0; have := congrArg Complex.im h0; simp at this; linarith
    have hc3 : ContinuousOn (fun v : ℝ => ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
      ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).continuousOn.inv₀ fun v _ => by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have hc4 : ContinuousOn (fun v : ℝ => (Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
      ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).continuousOn.inv₀ fun v _ => by
        intro h0; have := congrArg Complex.re h0; simp at this; linarith
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub]
    rw [hre_eq 0 R _ hc1, hre_eq 0 R _ hc2, him_eq (-R) R _ hc3, him_eq (-R) R _ hc4]
    have he1 : ∫ t in (0 : ℝ)..R, (((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹).re =
        (1 / 2) * Real.log ((R - w.re) ^ 2 + (R + w.im) ^ 2) - (1 / 2) * Real.log (w.re ^ 2 + (R + w.im) ^ 2) := by
      have hcongr : ∀ t : ℝ, (((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹).re = (t - w.re) / ((t - w.re) ^ 2 + (R + w.im) ^ 2) := by
        intro t; rw [Complex.inv_re, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun t _ => hcongr t, hlog_int 0 R (R + w.im) w.re hR_im1]; ring_nf
    have he2 : ∫ t in (0 : ℝ)..R, (((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹).re =
        (1 / 2) * Real.log ((R - w.re) ^ 2 + (R - w.im) ^ 2) - (1 / 2) * Real.log (w.re ^ 2 + (R - w.im) ^ 2) := by
      have hcongr : ∀ t : ℝ, (((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹).re = (t - w.re) / ((t - w.re) ^ 2 + (R - w.im) ^ 2) := by
        intro t; rw [Complex.inv_re, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun t _ => hcongr t, hlog_int 0 R (R - w.im) w.re hR_im2]; ring_nf
    have he3 : ∫ v in (-R)..R, (((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹).im =
        -((1 / 2) * Real.log ((R - w.im) ^ 2 + (R - w.re) ^ 2) - (1 / 2) * Real.log ((R + w.im) ^ 2 + (R - w.re) ^ 2)) := by
      have hcongr : ∀ v : ℝ, (((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹).im = -((v - w.im) / ((v - w.im) ^ 2 + (R - w.re) ^ 2)) := by
        intro v; rw [Complex.inv_im, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun v _ => hcongr v, intervalIntegral.integral_neg,
        hlog_int (-R) R (R - w.re) w.im (by linarith)]
      have : (-R - w.im) ^ 2 = (R + w.im) ^ 2 := by ring
      rw [this]
    have he4 : ∫ v in (-R)..R, ((Complex.I * (v : ℂ) - w)⁻¹).im =
        -((1 / 2) * Real.log ((R - w.im) ^ 2 + w.re ^ 2) - (1 / 2) * Real.log ((R + w.im) ^ 2 + w.re ^ 2)) := by
      have hcongr : ∀ v : ℝ, ((Complex.I * (v : ℂ) - w)⁻¹).im = -((v - w.im) / ((v - w.im) ^ 2 + w.re ^ 2)) := by
        intro v; rw [Complex.inv_im, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [intervalIntegral.integral_congr fun v _ => hcongr v, intervalIntegral.integral_neg,
        hlog_int (-R) R w.re w.im hw]
      have : (-R - w.im) ^ 2 = (R + w.im) ^ 2 := by ring
      rw [this]
    rw [he1, he2, he3, he4]
    have hs1 : (R - w.im) ^ 2 + (R - w.re) ^ 2 = (R - w.re) ^ 2 + (R - w.im) ^ 2 := add_comm _ _
    have hs2 : (R + w.im) ^ 2 + (R - w.re) ^ 2 = (R - w.re) ^ 2 + (R + w.im) ^ 2 := add_comm _ _
    have hs3 : (R - w.im) ^ 2 + w.re ^ 2 = w.re ^ 2 + (R - w.im) ^ 2 := add_comm _ _
    have hs4 : (R + w.im) ^ 2 + w.re ^ 2 = w.re ^ 2 + (R + w.im) ^ 2 := add_comm _ _
    rw [hs1, hs2, hs3, hs4]; ring
  -- Therefore `∫_{∂R} 1/(z - w) dz = 2 π I`, and splitting `h = G/(z - w) - G(w)/(z - w)` gives
  -- `∫_{∂R} G(z)/(z - w) dz = 2 π I * G(w)` for all `R ≥ R₀`!
  have hG_rect : ∀ R ≥ R₀,
      (∫ t in (0 : ℝ)..R, G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w)) -
      (∫ t in (0 : ℝ)..R, G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w)) +
      Complex.I * (∫ v in (-R)..R, G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)) -
      Complex.I * (∫ v in (-R)..R, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)) =
      2 * Real.pi * Complex.I * G w := by
    intro R hR
    have hR_re : w.re < R := by linarith [le_max_left (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im1 : 0 < R + w.im := by linarith [neg_abs_le w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    have hR_im2 : 0 < R - w.im := by linarith [le_abs_self w.im, le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
    have h1eq : (∫ t in (0 : ℝ)..R, ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) -
        (∫ t in (0 : ℝ)..R, ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) +
        Complex.I * (∫ v in (-R)..R, ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) -
        Complex.I * (∫ v in (-R)..R, (Complex.I * (v : ℂ) - w)⁻¹) = 2 * Real.pi * Complex.I := by
      apply Complex.ext
      · rw [h1_rect_re R hR]; simp
      · rw [h1_rect R hR]; simp
    have hh0 := hh_rect R hR
    -- On each edge, `z ≠ w`, so `h(z) = G(z)/(z - w) - G(w) * (z - w)⁻¹`!
    have he1 : ∫ t in (0 : ℝ)..R, h ((t : ℂ) - Complex.I * (R : ℂ)) =
        (∫ t in (0 : ℝ)..R, G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w)) -
        G w * ∫ t in (0 : ℝ)..R, ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹ := by
      have hcG : ContinuousOn (fun t : ℝ => G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w)) (uIcc 0 R) :=
        (hG_cont.comp (Complex.continuous_ofReal.sub continuous_const).continuousOn
          fun t ht => by rw [uIcc_of_le (le_trans hR₀_pos.le hR)] at ht; simp [ht.1]).div
          ((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).continuousOn
          fun t _ h0 => by have := congrArg Complex.im h0; simp at this; linarith
      have hc1 : ContinuousOn (fun t : ℝ => G w * ((t : ℂ) - Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
        continuousOn_const.mul (((Complex.continuous_ofReal.sub continuous_const).sub continuous_const).continuousOn.inv₀
          fun t _ h0 => by have := congrArg Complex.im h0; simp at this; linarith)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hcG.intervalIntegrable hc1.intervalIntegrable]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hne : (t : ℂ) - Complex.I * (R : ℂ) ≠ w := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
      dsimp only [h]; rw [if_neg hne, sub_div, div_eq_mul_inv (G w)]
    have he2 : ∫ t in (0 : ℝ)..R, h ((t : ℂ) + Complex.I * (R : ℂ)) =
        (∫ t in (0 : ℝ)..R, G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w)) -
        G w * ∫ t in (0 : ℝ)..R, ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹ := by
      have hcG : ContinuousOn (fun t : ℝ => G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w)) (uIcc 0 R) :=
        (hG_cont.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
          fun t ht => by rw [uIcc_of_le (le_trans hR₀_pos.le hR)] at ht; simp [ht.1]).div
          ((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn
          fun t _ h0 => by have := congrArg Complex.im h0; simp at this; linarith
      have hc1 : ContinuousOn (fun t : ℝ => G w * ((t : ℂ) + Complex.I * (R : ℂ) - w)⁻¹) (uIcc 0 R) :=
        continuousOn_const.mul (((Complex.continuous_ofReal.add continuous_const).sub continuous_const).continuousOn.inv₀
          fun t _ h0 => by have := congrArg Complex.im h0; simp at this; linarith)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hcG.intervalIntegrable hc1.intervalIntegrable]
      refine intervalIntegral.integral_congr fun t _ => ?_
      have hne : (t : ℂ) + Complex.I * (R : ℂ) ≠ w := fun h0 => by have := congrArg Complex.im h0; simp at this; linarith
      dsimp only [h]; rw [if_neg hne, sub_div, div_eq_mul_inv (G w)]
    have he3 : ∫ v in (-R)..R, h ((R : ℂ) + Complex.I * (v : ℂ)) =
        (∫ v in (-R)..R, G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)) -
        G w * ∫ v in (-R)..R, ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹ := by
      have hcG : ContinuousOn (fun v : ℝ => G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)) (uIcc (-R) R) :=
        (hGu_cont R (le_trans hR₀_pos.le hR)).continuousOn.div
          ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).continuousOn
          fun v _ h0 => by have := congrArg Complex.re h0; simp at this; linarith
      have hc1 : ContinuousOn (fun v : ℝ => G w * ((R : ℂ) + Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
        continuousOn_const.mul (((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const).continuousOn.inv₀
          fun v _ h0 => by have := congrArg Complex.re h0; simp at this; linarith)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hcG.intervalIntegrable hc1.intervalIntegrable]
      refine intervalIntegral.integral_congr fun v _ => ?_
      have hne : (R : ℂ) + Complex.I * (v : ℂ) ≠ w := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
      dsimp only [h]; rw [if_neg hne, sub_div, div_eq_mul_inv (G w)]
    have he4 : ∫ v in (-R)..R, h (Complex.I * (v : ℂ)) =
        (∫ v in (-R)..R, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)) -
        G w * ∫ v in (-R)..R, (Complex.I * (v : ℂ) - w)⁻¹ := by
      have hcG : ContinuousOn (fun v : ℝ => G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)) (uIcc (-R) R) :=
        ((hGu_cont 0 (le_refl 0)).congr (fun v => by simp)).continuousOn.div
          ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).continuousOn
          fun v _ h0 => by have := congrArg Complex.re h0; simp at this; linarith
      have hc1 : ContinuousOn (fun v : ℝ => G w * (Complex.I * (v : ℂ) - w)⁻¹) (uIcc (-R) R) :=
        continuousOn_const.mul (((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).continuousOn.inv₀
          fun v _ h0 => by have := congrArg Complex.re h0; simp at this; linarith)
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hcG.intervalIntegrable hc1.intervalIntegrable]
      refine intervalIntegral.integral_congr fun v _ => ?_
      have hne : Complex.I * (v : ℂ) ≠ w := fun h0 => by have := congrArg Complex.re h0; simp at this; linarith
      dsimp only [h]; rw [if_neg hne, sub_div, div_eq_mul_inv (G w)]
    rw [he1, he2, he3, he4] at hh0
    linear_combination hh0 + G w * h1eq
  -- Let `R → ∞` in `hG_rect`: top, bottom, right edges → `0`, left edge → `I * ∫ G(iv)/(w - iv) dv`!
  have htop_lim : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => C / (1 + R) ^ 4 * (R / (R - |w.im|))) ?_ ?_
    · filter_upwards [eventually_ge_atTop R₀] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
      have hR_im : 0 < R - |w.im| := by linarith [le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
      calc ‖∫ t in (0 : ℝ)..R, G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w)‖
          ≤ (C / (1 + R) ^ 4 / (R - |w.im|)) * |R - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
            rw [Set.uIoc_of_le hR_pos.le] at ht
            rw [norm_div]
            have hnum : ‖G ((t : ℂ) + Complex.I * (R : ℂ))‖ ≤ C / (1 + R) ^ 4 := by
              simpa [abs_of_pos hR_pos] using hG_bound t R ht.1.le
            have hden : R - |w.im| ≤ ‖(t : ℂ) + Complex.I * (R : ℂ) - w‖ := by
              have h1 := Complex.abs_im_le_norm ((t : ℂ) + Complex.I * (R : ℂ) - w)
              simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
                Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add] at h1
              linarith [le_abs_self (R - w.im), le_abs_self w.im]
            exact div_le_div₀ (by positivity) hnum hR_im hden
        _ = C / (1 + R) ^ 4 * (R / (R - |w.im|)) := by rw [sub_zero, abs_of_pos hR_pos]; ring
    · have h1 : Tendsto (fun R : ℝ => C / (1 + R) ^ 4) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id))
      have h2 : Tendsto (fun R : ℝ => R / (R - |w.im|)) atTop (nhds 1) := by
        have h3 : Tendsto (fun R : ℝ => (1 - |w.im| / R)⁻¹) atTop (nhds ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
        simp only [sub_zero, inv_one] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (|w.im| + 1)] with R hR
        have hR0 : R ≠ 0 := by linarith [abs_nonneg w.im]
        have hR1 : R - |w.im| ≠ 0 := by linarith
        field_simp [hR0, hR1]
      simpa using h1.mul h2
  have hbot_lim : Tendsto (fun R : ℝ => ∫ t in (0 : ℝ)..R, G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => C / (1 + R) ^ 4 * (R / (R - |w.im|))) ?_ ?_
    · filter_upwards [eventually_ge_atTop R₀] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
      have hR_im : 0 < R - |w.im| := by linarith [le_max_right (2 * w.re + 1) (2 * |w.im| + 2)]
      calc ‖∫ t in (0 : ℝ)..R, G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w)‖
          ≤ (C / (1 + R) ^ 4 / (R - |w.im|)) * |R - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
            rw [Set.uIoc_of_le hR_pos.le] at ht
            rw [norm_div]
            have hnum : ‖G ((t : ℂ) - Complex.I * (R : ℂ))‖ ≤ C / (1 + R) ^ 4 := by
              have h := hG_bound t (-R) ht.1.le
              rw [abs_neg, abs_of_pos hR_pos] at h
              convert h using 2; push_cast; ring
            have hden : R - |w.im| ≤ ‖(t : ℂ) - Complex.I * (R : ℂ) - w‖ := by
              have h1 := Complex.abs_im_le_norm ((t : ℂ) - Complex.I * (R : ℂ) - w)
              simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
                Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub] at h1
              linarith [neg_abs_le (-R - w.im), neg_abs_le w.im]
            exact div_le_div₀ (by positivity) hnum hR_im hden
        _ = C / (1 + R) ^ 4 * (R / (R - |w.im|)) := by rw [sub_zero, abs_of_pos hR_pos]; ring
    · have h1 : Tendsto (fun R : ℝ => C / (1 + R) ^ 4) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).comp (Filter.tendsto_atTop_add_const_left atTop 1 tendsto_id))
      have h2 : Tendsto (fun R : ℝ => R / (R - |w.im|)) atTop (nhds 1) := by
        have h3 : Tendsto (fun R : ℝ => (1 - |w.im| / R)⁻¹) atTop (nhds ((1 - 0)⁻¹)) :=
          (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)).inv₀ (by norm_num)
        simp only [sub_zero, inv_one] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop (|w.im| + 1)] with R hR
        have hR0 : R ≠ 0 := by linarith [abs_nonneg w.im]
        have hR1 : R - |w.im| ≠ 0 := by linarith
        field_simp [hR0, hR1]
      simpa using h1.mul h2
  have hright_lim : Tendsto (fun R : ℝ => ∫ v in (-R)..R, G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w))
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' (a := fun R : ℝ => (R - w.re)⁻¹ * ∫ v : ℝ, C / (1 + |v|) ^ 4) ?_ ?_
    · filter_upwards [eventually_ge_atTop R₀] with R hR
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      have hR_pos : 0 < R := lt_of_lt_of_le hR₀_pos hR
      have hR_re : 0 < R - w.re := by linarith [le_max_left (2 * w.re + 1) (2 * |w.im| + 2)]
      calc ‖∫ v in (-R)..R, G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)‖
          ≤ ∫ v in (-R)..R, ‖G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by linarith)
        _ ≤ ∫ v in (-R)..R, (R - w.re)⁻¹ * (C / (1 + |v|) ^ 4) := by
            refine intervalIntegral.integral_mono_on (by linarith) ?_ (hint_inv4.const_mul _).intervalIntegrable fun v _ => ?_
            · exact (((hGu_cont R hR_pos.le).div
                ((continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).sub continuous_const)
                fun v h0 => by have := congrArg Complex.re h0; simp at this; linarith).norm).intervalIntegrable (-R) R
            · rw [norm_div, inv_mul_eq_div, div_eq_mul_inv (C / _), ← div_eq_mul_inv]
              have hden : R - w.re ≤ ‖(R : ℂ) + Complex.I * (v : ℂ) - w‖ := by
                have h1 := Complex.abs_re_le_norm ((R : ℂ) + Complex.I * (v : ℂ) - w)
                simp at h1; linarith [le_abs_self (R - w.re)]
              exact div_le_div₀ (by positivity) (hG_bound R v hR_pos.le) hR_re hden
        _ = (R - w.re)⁻¹ * ∫ v in (-R)..R, C / (1 + |v|) ^ 4 := intervalIntegral.integral_const_mul _ _
        _ ≤ (R - w.re)⁻¹ * ∫ v : ℝ, C / (1 + |v|) ^ 4 := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hR_re.le)
            rw [intervalIntegral.integral_of_le (by linarith)]
            exact setIntegral_le_integral hint_inv4 (Filter.Eventually.of_forall fun v => by positivity)
    · have h1 : Tendsto (fun R : ℝ => (R - w.re)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using h1.mul tendsto_const_nhds
  have hleft_lim : Tendsto (fun R : ℝ => ∫ v in (-R)..R, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w))
      atTop (nhds (∫ v : ℝ, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w))) := by
    have hint_l : Integrable (fun v : ℝ => G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)) volume := by
      refine (hint_inv4.const_mul w.re⁻¹).mono'
        ((((hGu_cont 0 (le_refl 0)).congr (fun v => by simp)).div
          ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const)
          fun v h0 => by have := congrArg Complex.re h0; simp at this; linarith).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [norm_div, inv_mul_eq_div]
      have hden : w.re ≤ ‖Complex.I * (v : ℂ) - w‖ := by
        have h1 := Complex.abs_re_le_norm (Complex.I * (v : ℂ) - w)
        simp at h1; linarith [abs_nonneg w.re, le_abs_self w.re]
      exact div_le_div₀ (by positivity) (by simpa using hG_bound 0 v (le_refl 0)) hw hden
    exact intervalIntegral_tendsto_integral hint_l tendsto_neg_atTop_atBot tendsto_id
  have hcomb := ((hbot_lim.sub htop_lim).add ((tendsto_const_nhds (x := Complex.I)).mul hright_lim)).sub
    ((tendsto_const_nhds (x := Complex.I)).mul hleft_lim)
  have hconst_lim : Tendsto (fun R : ℝ =>
      (∫ t in (0 : ℝ)..R, G ((t : ℂ) - Complex.I * (R : ℂ)) / ((t : ℂ) - Complex.I * (R : ℂ) - w)) -
      (∫ t in (0 : ℝ)..R, G ((t : ℂ) + Complex.I * (R : ℂ)) / ((t : ℂ) + Complex.I * (R : ℂ) - w)) +
      Complex.I * (∫ v in (-R)..R, G ((R : ℂ) + Complex.I * (v : ℂ)) / ((R : ℂ) + Complex.I * (v : ℂ) - w)) -
      Complex.I * (∫ v in (-R)..R, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)))
      atTop (nhds (2 * Real.pi * Complex.I * G w)) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop R₀] with R hR; exact (hG_rect R hR).symm)
  have heq_lim := tendsto_nhds_unique hconst_lim hcomb
  simp only [sub_self, mul_zero, add_zero, zero_sub] at heq_lim
  have hneg_eq : -(Complex.I * ∫ v : ℝ, G (Complex.I * (v : ℂ)) / (Complex.I * (v : ℂ) - w)) =
      Complex.I * ∫ v : ℝ, G (Complex.I * (v : ℂ)) / (w - Complex.I * (v : ℂ)) := by
    rw [← mul_neg, ← integral_neg]; congr 2; ext v; rw [← div_neg, neg_sub]
  rw [hneg_eq] at heq_lim
  have hpi_ne : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (mul_pos zero_lt_two Real.pi_pos).ne'
  have hcancel : (2 * Real.pi : ℂ) * G w = ∫ v : ℝ, G (Complex.I * (v : ℂ)) / (w - Complex.I * (v : ℂ)) := by
    have : Complex.I * ((2 * Real.pi : ℂ) * G w) = Complex.I * ∫ v : ℝ, G (Complex.I * (v : ℂ)) / (w - Complex.I * (v : ℂ)) := by
      linear_combination heq_lim
    exact mul_left_cancel₀ Complex.I_ne_zero this
  rw [← hcancel, inv_mul_cancel_left₀ hpi_ne]

end InfoTheory.PaperProofs.DelsarteLpAirySecondOrder