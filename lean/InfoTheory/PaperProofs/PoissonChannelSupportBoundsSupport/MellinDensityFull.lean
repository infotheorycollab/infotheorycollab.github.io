/-
Copyright (c) 2026 Antigravity Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.DigammaMeasure
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.MellinAsymptotics
import InfoTheory.PaperProofs.PoissonChannelSupportBoundsSupport.GramUnitaryMeasure
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Lemma 4 (Complete): Fourier Inversion and Smooth Density of `ρ`

Closes Handover item 4 for Lemma 4 (`lem:mellin-density`) of
`paper/poisson-channel-support-bounds/main.tex`:

1. `measure_eq_withDensity_of_integrable_charFun`: general Fourier inversion for any finite
   positive Borel measure `μ` on `ℝ` with integrable characteristic function `charFun μ`:
   `μ = volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity μ z))`, where
   `invFourierDensity μ z = (2π)⁻¹ (∫ t, exp (-i t z) charFun μ t).re` is continuous and ≥ 0.
2. `digammaMeasure_has_mellin_density`: for `ρ = digammaMeasure h`, `ρ` is absolutely
   continuous on `(0, ∞)` with a continuous nonnegative density `ρ'` that equals
   `mellinRhoDensity u` for every `u ≥ 1`, satisfies `sup_{u ≥ 1} √u ρ'(u) < ∞`, and
   `√u ρ'(u) → c_*` as `u → ∞`.
-/

open scoped BigOperators Topology Classical Real
open Filter Real Set MeasureTheory

namespace InfoTheory.PaperProofs.PoissonChannelSupportBounds

/-! ### Part 1: General Fourier Inversion for Finite Measures with Integrable `charFun` -/

/-- Inverse Fourier density `(2π)⁻¹ Re ∫ exp(-i t z) charFun μ t dt` of a finite measure `μ`. -/
noncomputable def invFourierDensity (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) * charFun μ t).re

/-- Gaussian-mollified density `(μ * φ_ε)(z) = ∫ y, (2π ε)^{-1/2} exp(-(z-y)^2/(2ε)) dμ(y)`. -/
noncomputable def gaussMollify (μ : Measure ℝ) (ε z : ℝ) : ℝ :=
  ∫ y : ℝ, (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε)) ∂μ

lemma continuous_gaussPdf : Continuous gaussPdf := by
  unfold gaussPdf; fun_prop

lemma gaussMollify_nonneg (μ : Measure ℝ) {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    0 ≤ gaussMollify μ ε z :=
  integral_nonneg fun _ => by positivity

/-- Exact Fourier representation of `gaussMollify μ ε z`:
    `gaussMollify μ ε z = (2π)⁻¹ Re ∫ exp(-i t z) exp(-ε t^2 / 2) charFun μ t dt`. -/
lemma gaussMollify_eq_fourier (μ : Measure ℝ) [IsFiniteMeasure μ] {ε : ℝ} (hε : 0 < ε) (z : ℝ) :
    gaussMollify μ ε z =
      (2 * Real.pi)⁻¹ *
        (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
          Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t).re := by
  -- Use Fubini on (t, y) ↦ exp(i (y - z) t) * exp(-ε t^2 / 2) with respect to volume × μ
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-Complex.I * (p.1 : ℂ) * (z : ℂ)) *
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) *
      Complex.exp ((p.1 : ℂ) * (p.2 : ℂ) * Complex.I)) (volume.prod μ) := by
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ =>
        Complex.exp (-Complex.I * (p.1 : ℂ) * (z : ℂ)) *
        Complex.exp (-((ε / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) *
        Complex.exp ((p.1 : ℂ) * (p.2 : ℂ) * Complex.I)) (volume.prod μ) := by
      fun_prop
    have hnorm : ∀ p : ℝ × ℝ,
        ‖Complex.exp (-Complex.I * (p.1 : ℂ) * (z : ℂ)) *
          Complex.exp (-((ε / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2) *
          Complex.exp ((p.1 : ℂ) * (p.2 : ℂ) * Complex.I)‖ =
        Real.exp (-(ε / 2) * p.1 ^ 2) := by
      intro p
      rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, Complex.norm_exp]
      have h1 : (-Complex.I * (p.1 : ℂ) * (z : ℂ)).re = 0 := by simp
      have h2 : (-((ε / 2 : ℝ) : ℂ) * (p.1 : ℂ) ^ 2).re = -(ε / 2) * p.1 ^ 2 := by
        simp [sq]
      have h3 : ((p.1 : ℂ) * (p.2 : ℂ) * Complex.I).re = 0 := by simp
      rw [h1, h2, h3, Real.exp_zero, one_mul, mul_one]
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-(ε / 2) * p.1 ^ 2)) (volume.prod μ) :=
      (integrable_exp_neg_mul_sq (half_pos hε)).comp_fst μ
    exact hdom.mono' hmeas (Eventually.of_forall fun p => (hnorm p).le)
  have hswap := integral_integral_swap (f := fun t y : ℝ =>
      Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) hint_prod
  -- LHS of hswap is ∫ t, exp(-i t z) * exp(-ε t^2 / 2) * charFun μ t
  have hlhs : (∫ t : ℝ, ∫ y : ℝ,
      Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂μ) =
      ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
        Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t := by
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    dsimp only
    rw [integral_const_mul, charFun_apply_real]
  -- RHS of hswap evaluates the inner Gaussian integral for each y
  have hrhs : (∫ y : ℝ, ∫ t : ℝ,
      Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
      Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
      Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂volume ∂μ) =
      ∫ y : ℝ, ((Real.sqrt (2 * Real.pi / ε) * Real.exp (-((z - y) ^ 2) / (2 * ε)) : ℝ) : ℂ) ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hb : 0 < ((ε / 2 : ℝ) : ℂ).re := by simp [half_pos hε]
    have hf := fourierIntegral_gaussian hb ((y - z : ℝ) : ℂ)
    have hrew : (fun t : ℝ =>
        Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
        Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) *
        Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) =
        (fun t : ℝ =>
          Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (t : ℂ)) *
          Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
      ext t
      have h1 : Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((y - z : ℝ) : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc _ = (Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) := by ring
        _ = _ := by rw [h1]
    rw [hrew, hf]
    have hsqrt : (Real.pi / ((ε / 2 : ℝ) : ℂ)) ^ ((1 : ℂ) / 2) = ((Real.sqrt (2 * Real.pi / ε) : ℝ) : ℂ) := by
      rw [show (Real.pi : ℂ) / ((ε / 2 : ℝ) : ℂ) = ((2 * Real.pi / ε : ℝ) : ℂ) by push_cast; field_simp]
      rw [show ((1 : ℂ) / 2) = (((1 / 2 : ℝ) : ℝ) : ℂ) by push_cast; rfl]
      rw [← Complex.ofReal_cpow (by positivity : 0 ≤ 2 * Real.pi / ε)]
      simp [Real.sqrt_eq_rpow]
    have hexp : Complex.exp (-(((y - z : ℝ) : ℂ) ^ 2) / (4 * ((ε / 2 : ℝ) : ℂ))) =
        ((Real.exp (-((z - y) ^ 2) / (2 * ε)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp; ring
    rw [hsqrt, hexp, ← Complex.ofReal_mul]
  rw [hlhs, hrhs] at hswap
  have hofReal : (∫ y : ℝ, ((Real.sqrt (2 * Real.pi / ε) * Real.exp (-((z - y) ^ 2) / (2 * ε)) : ℝ) : ℂ) ∂μ) =
      ((∫ y : ℝ, Real.sqrt (2 * Real.pi / ε) * Real.exp (-((z - y) ^ 2) / (2 * ε)) ∂μ : ℝ) : ℂ) := by
    have hint_r : Integrable (fun y : ℝ => Real.sqrt (2 * Real.pi / ε) * Real.exp (-((z - y) ^ 2) / (2 * ε))) μ := by
      refine (integrable_const (Real.sqrt (2 * Real.pi / ε))).mono' (by fun_prop : Continuous _).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
        have : 0 ≤ (z - y) ^ 2 / (2 * ε) := by positivity
        rw [neg_div]; linarith))
    exact ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_r
  rw [hswap, hofReal, Complex.ofReal_re, ← integral_const_mul]
  unfold gaussMollify
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hpi : 0 < Real.pi := Real.pi_pos
  have hconst : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / ε) = (Real.sqrt (2 * Real.pi * ε))⁻¹ := by
    have h1 : 0 < Real.sqrt (2 * Real.pi * ε) := by positivity
    have h2 : 0 < Real.sqrt (2 * Real.pi / ε) := by positivity
    have hsq : ((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / ε)) ^ 2 = ((Real.sqrt (2 * Real.pi * ε))⁻¹) ^ 2 := by
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hsq
  symm
  calc (2 * Real.pi)⁻¹ * (Real.sqrt (2 * Real.pi / ε) * Real.exp (-((z - y) ^ 2) / (2 * ε)))
      = ((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / ε)) * Real.exp (-((z - y) ^ 2) / (2 * ε)) := by ring
    _ = (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε)) := by rw [hconst]

/-- Helper for Fourier inversion: for every `s ∈ ℝ` and `δ > 0`, testing `invFourierDensity μ`
    against `exp(i s z - δ z^2 / 2)` matches `μ`. -/
lemma invFourierDensity_test_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ) volume)
    (hmoll_le : ∀ {ε : ℝ}, 0 < ε → ∀ z : ℝ, gaussMollify μ ε z ≤ (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖)
    (hmoll_tendsto : ∀ z : ℝ, Tendsto (fun ε : ℝ => gaussMollify μ ε z) (𝓝[>] 0) (𝓝 (invFourierDensity μ z)))
    (s δ : ℝ) (hδ : 0 < δ) :
    ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
      ((Real.exp (-(δ / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ) =
    ∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
      ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) ∂μ := by
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖
  have hlim1 : Tendsto (fun ε : ℝ =>
      ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) * gaussMollify μ ε z : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun z => Real.exp (-(δ / 2) * z ^ 2) * M) ?_ ?_
      ((integrable_exp_neg_mul_sq (half_pos hδ)).mul_const M) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont_moll : Continuous (gaussMollify μ ε) := by
        unfold gaussMollify
        refine continuous_of_dominated (bound := fun _ => (Real.sqrt (2 * Real.pi * ε))⁻¹) ?_ ?_
          (integrable_const _) ?_
        · intro z; exact (by fun_prop : Continuous _).aestronglyMeasurable
        · intro z; refine Eventually.of_forall fun y => ?_
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
            have hε0 : 0 < ε := Set.mem_Ioi.mp hε
            have : 0 ≤ (z - y) ^ 2 / (2 * ε) := by positivity
            rw [neg_div]; linarith))
        · refine Eventually.of_forall fun y => by fun_prop
      exact (by fun_prop : Continuous _).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      refine Eventually.of_forall fun z => ?_
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (gaussMollify_nonneg μ (Set.mem_Ioi.mp hε) z))]
      have hre0 : ((s : ℂ) * (z : ℂ) * Complex.I).re = 0 := by simp
      rw [hre0, Real.exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_left (hmoll_le (Set.mem_Ioi.mp hε) z) (Real.exp_pos _).le
    · refine Eventually.of_forall fun z => ?_
      refine tendsto_const_nhds.mul ?_
      exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.mul (hmoll_tendsto z))
  have hfub : ∀ {ε : ℝ}, 0 < ε →
      (∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) * gaussMollify μ ε z : ℝ) : ℂ)) =
      ∫ y : ℝ, (∫ u : ℝ,
        Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) ∂μ := by
    intro ε hε
    have hint_zy : Integrable (fun p : ℝ × ℝ =>
        Complex.exp ((s : ℂ) * (p.1 : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * p.1 ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((p.1 - p.2) ^ 2) / (2 * ε))) : ℝ) : ℂ))
        (volume.prod μ) := by
      have hdom : Integrable (fun p : ℝ × ℝ =>
          Real.exp (-(δ / 2) * p.1 ^ 2) * (Real.sqrt (2 * Real.pi * ε))⁻¹) (volume.prod μ) :=
        ((integrable_exp_neg_mul_sq (half_pos hδ)).mul_const _).comp_fst μ
      refine hdom.mono' (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hre0 : ((s : ℂ) * (p.1 : ℂ) * Complex.I).re = 0 := by simp
      rw [hre0, Real.exp_zero, one_mul]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (p.1 - p.2) ^ 2 / (2 * ε) := by positivity
          rw [neg_div]; linarith))) (Real.exp_pos _).le
    have hsw := integral_integral_swap (f := fun z y : ℝ =>
        Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε))) : ℝ) : ℂ)) hint_zy
    have hlhs_eq : (∫ z : ℝ, ∫ y : ℝ,
        Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε))) : ℝ) : ℂ) ∂μ) =
        ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * z ^ 2) * gaussMollify μ ε z : ℝ) : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      have hpush : (fun y : ℝ =>
          Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * z ^ 2) *
            ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε))) : ℝ) : ℂ)) =
          (fun y : ℝ =>
            (Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) * ((Real.exp (-(δ / 2) * z ^ 2) : ℝ) : ℂ)) *
            Complex.ofRealCLM ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε)))) := by
        ext y; change _ = _ * (((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε)) : ℝ) : ℂ)
        push_cast; ring
      have hint_moll : Integrable (fun y : ℝ => (Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε))) μ := by
        refine (integrable_const ((Real.sqrt (2 * Real.pi * ε))⁻¹)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by
          have : 0 ≤ (z - y) ^ 2 / (2 * ε) := by positivity
          rw [neg_div]; linarith))
      rw [hpush, integral_const_mul, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hint_moll]
      change _ * ((gaussMollify μ ε z : ℝ) : ℂ) = _
      push_cast; ring
    rw [hlhs_eq] at hsw
    rw [hsw]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    have hsub1 := integral_add_left_eq_self (μ := volume)
      (fun z : ℝ => Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((z - y) ^ 2) / (2 * ε))) : ℝ) : ℂ)) y
    have hsub2 := Measure.integral_comp_mul_left
      (fun w : ℝ => Complex.exp ((s : ℂ) * ((y + w : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * (y + w) ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(w ^ 2) / (2 * ε))) : ℝ) : ℂ)) (Real.sqrt ε)
    simp only [abs_inv, abs_of_pos (Real.sqrt_pos.mpr hε)] at hsub2
    rw [← hsub1]
    have hcongr1 : (∫ w : ℝ, Complex.exp ((s : ℂ) * ((y + w : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * (y + w) ^ 2) *
            ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((y + w - y) ^ 2) / (2 * ε))) : ℝ) : ℂ)) =
        ∫ w : ℝ, Complex.exp ((s : ℂ) * ((y + w : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * (y + w) ^ 2) *
            ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-(w ^ 2) / (2 * ε))) : ℝ) : ℂ) := by
      refine integral_congr_ae (Eventually.of_forall fun w => by ring_nf)
    rw [hcongr1]
    have hsmul : ∫ u : ℝ, Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ) =
        Real.sqrt ε • ∫ u : ℝ, Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) *
          ((Real.sqrt (2 * Real.pi * ε))⁻¹ * Real.exp (-((Real.sqrt ε * u) ^ 2) / (2 * ε))) : ℝ) : ℂ) := by
      rw [← integral_smul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only
      rw [Complex.real_smul]
      have hsqrt_split : Real.sqrt (2 * Real.pi * ε) = Real.sqrt (2 * Real.pi) * Real.sqrt ε :=
        Real.sqrt_mul (by positivity) ε
      have hsq : (Real.sqrt ε * u) ^ 2 / (2 * ε) = u ^ 2 / 2 := by
        rw [mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
      unfold gaussPdf
      rw [hsqrt_split, mul_inv, show -((Real.sqrt ε * u) ^ 2) / (2 * ε) = -(u ^ 2) / 2 by
        rw [neg_div, neg_div, hsq]]
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
      push_cast; field_simp [hne]
    rw [hsmul, hsub2, ← smul_assoc, smul_eq_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hε).ne', one_smul]
  have hlim2 : Tendsto (fun ε : ℝ =>
      ∫ y : ℝ, (∫ u : ℝ,
        Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) ∂μ)
      (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) ∂μ)) := by
    have hgauss_int : ∫ u : ℝ, gaussPdf u = 1 := by
      unfold gaussPdf
      rw [integral_const_mul, show (fun u : ℝ => Real.exp (-(u ^ 2) / 2)) =
          (fun u : ℝ => Real.exp (-(1 / 2 : ℝ) * u ^ 2)) by ext u; ring_nf,
        integral_gaussian, show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
        inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']
    have hgauss_integrable : Integrable gaussPdf volume := by
      unfold gaussPdf
      have h1 := (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (Real.sqrt (2 * Real.pi))⁻¹
      refine h1.congr (Eventually.of_forall fun u => ?_)
      dsimp only; congr 2; ring
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε _
      have hcont_y : Continuous (fun y : ℝ => ∫ u : ℝ,
          Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) := by
        refine continuous_of_dominated (bound := gaussPdf) ?_ ?_ hgauss_integrable ?_
        · intro y
          have hc1 : Continuous (fun u : ℝ => Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I)) := by fun_prop
          have hc2 : Continuous (fun u : ℝ => ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((by fun_prop : Continuous _).mul continuous_gaussPdf)
          exact (hc1.mul hc2).aestronglyMeasurable
        · intro y; refine Eventually.of_forall fun u => ?_
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold gaussPdf; positivity))]
          have hre0 : ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [hre0, Real.exp_zero, one_mul]
          exact mul_le_of_le_one_left (by unfold gaussPdf; positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y + Real.sqrt ε * u)]))
        · refine Eventually.of_forall fun u => by fun_prop
      exact hcont_y.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine Eventually.of_forall fun y => ?_
      calc ‖∫ u : ℝ, Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)‖
          ≤ ∫ u : ℝ, ‖Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u : ℝ, gaussPdf u := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hgauss_integrable
              (Eventually.of_forall fun u => ?_)
            dsimp only
            rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold gaussPdf; positivity))]
            have hre0 : ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I).re = 0 := by simp
            rw [hre0, Real.exp_zero, one_mul]
            exact mul_le_of_le_one_left (by unfold gaussPdf; positivity)
              (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y + Real.sqrt ε * u)]))
        _ = 1 := hgauss_int
    · refine Eventually.of_forall fun y => ?_
      have hinner : Tendsto (fun ε : ℝ => ∫ u : ℝ,
          Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ))
          (𝓝[>] 0)
          (𝓝 (∫ u : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
            ((Real.exp (-(δ / 2) * y ^ 2) * gaussPdf u : ℝ) : ℂ))) := by
        refine tendsto_integral_filter_of_dominated_convergence gaussPdf ?_ ?_ hgauss_integrable ?_
        · filter_upwards [self_mem_nhdsWithin] with ε _
          have hc1 : Continuous (fun u : ℝ => Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I)) := by fun_prop
          have hc2 : Continuous (fun u : ℝ => ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) :=
            Complex.continuous_ofReal.comp ((by fun_prop : Continuous _).mul continuous_gaussPdf)
          exact (hc1.mul hc2).aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε _
          refine Eventually.of_forall fun u => ?_
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by unfold gaussPdf; positivity))]
          have hre0 : ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I).re = 0 := by simp
          rw [hre0, Real.exp_zero, one_mul]
          exact mul_le_of_le_one_left (by unfold gaussPdf; positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y + Real.sqrt ε * u)]))
        · refine Eventually.of_forall fun u => ?_
          have hc : Continuous (fun ε : ℝ =>
              Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ)) := by fun_prop
          have ht : Tendsto (fun ε : ℝ =>
              Complex.exp ((s : ℂ) * ((y + Real.sqrt ε * u : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * (y + Real.sqrt ε * u) ^ 2) * gaussPdf u : ℝ) : ℂ))
              (𝓝[>] 0) (𝓝 (Complex.exp ((s : ℂ) * ((y + Real.sqrt 0 * u : ℝ) : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * (y + Real.sqrt 0 * u) ^ 2) * gaussPdf u : ℝ) : ℂ))) :=
            (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using ht
      have hval : ∫ u : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * y ^ 2) * gaussPdf u : ℝ) : ℂ) =
          Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) * ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) := by
        have hrew : (fun u : ℝ => Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
            ((Real.exp (-(δ / 2) * y ^ 2) * gaussPdf u : ℝ) : ℂ)) =
            (fun u : ℝ => (Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
              ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ)) * Complex.ofRealCLM (gaussPdf u)) := by
          ext u; change _ = _ * ((gaussPdf u : ℝ) : ℂ); push_cast; ring
        rw [hrew, integral_const_mul, ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM hgauss_integrable,
          hgauss_int]
        simp
      rw [hval] at hinner
      exact hinner
  have hlim2' : Tendsto (fun ε : ℝ =>
      ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) * gaussMollify μ ε z : ℝ) : ℂ))
      (𝓝[>] 0)
      (𝓝 (∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) ∂μ)) :=
    hlim2.congr' (eventually_nhdsWithin_of_forall fun ε hε => (hfub hε).symm)
  exact tendsto_nhds_unique hlim1 hlim2'

/-- **General Fourier Inversion for Finite Positive Measures:**
    If `μ` is a finite measure on `ℝ` with `Integrable (charFun μ) volume`, then
    `invFourierDensity μ` is continuous, nonnegative, integrable, and
    `μ = volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity μ z))`. -/
theorem measure_eq_withDensity_of_integrable_charFun (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hφ : Integrable (charFun μ) volume) :
    Continuous (invFourierDensity μ) ∧
    (∀ z : ℝ, 0 ≤ invFourierDensity μ z) ∧
    Integrable (invFourierDensity μ) volume ∧
    μ = volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity μ z)) := by
  -- Step 1: Continuity of invFourierDensity μ by dominated convergence
  have hcont : Continuous (invFourierDensity μ) := by
    unfold invFourierDensity
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    refine continuous_of_dominated (bound := fun t => ‖charFun μ t‖) ?_ ?_ hφ.norm ?_
    · intro z
      exact ((by fun_prop : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)))).aestronglyMeasurable).mul
        hφ.aestronglyMeasurable
    · intro z
      refine Eventually.of_forall fun t => ?_
      rw [norm_mul, Complex.norm_exp]
      have : (-Complex.I * (t : ℂ) * (z : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero, one_mul]
    · refine Eventually.of_forall fun t => ?_
      fun_prop
  -- Step 2: Uniform bound and pointwise convergence gaussMollify μ ε z → invFourierDensity μ z as ε → 0⁺
  set M : ℝ := (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖
  have hM_nn : 0 ≤ M := by
    dsimp [M]; exact mul_nonneg (by positivity) (integral_nonneg fun _ => norm_nonneg _)
  have hmoll_le : ∀ {ε : ℝ}, 0 < ε → ∀ z : ℝ, gaussMollify μ ε z ≤ M := by
    intro ε hε z
    rw [gaussMollify_eq_fourier μ hε z]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t).re
        ≤ ‖∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t‖ := Complex.re_le_norm _
      _ ≤ ∫ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ, ‖charFun μ t‖ := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) hφ.norm
            (Eventually.of_forall fun t => ?_)
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
          have h1 : (-Complex.I * (t : ℂ) * (z : ℂ)).re = 0 := by simp
          have h2 : (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2).re = -(ε / 2) * t ^ 2 := by simp [sq]
          rw [h1, h2, Real.exp_zero, one_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))
  have hmoll_tendsto : ∀ z : ℝ, Tendsto (fun ε : ℝ => gaussMollify μ ε z) (𝓝[>] 0) (𝓝 (invFourierDensity μ z)) := by
    intro z
    have htend : Tendsto (fun ε : ℝ =>
        ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
          Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2) * charFun μ t)
        (𝓝[>] 0) (𝓝 (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) * charFun μ t)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t => ‖charFun μ t‖) ?_ ?_ hφ.norm ?_
      · filter_upwards [self_mem_nhdsWithin] with ε _
        have hc1 : Continuous (fun t : ℝ => Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)) *
            Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by fun_prop
        exact hc1.aestronglyMeasurable.mul hφ.aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine Eventually.of_forall fun t => ?_
        rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
        have h1 : (-Complex.I * (t : ℂ) * (z : ℂ)).re = 0 := by simp
        have h2 : (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2).re = -(ε / 2) * t ^ 2 := by simp [sq]
        rw [h1, h2, Real.exp_zero, one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hε, sq_nonneg t]))
      · refine Eventually.of_forall fun t => ?_
        have h0 : Tendsto (fun ε : ℝ => Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))
            (𝓝[>] 0) (𝓝 1) := by
          have hc : Continuous (fun ε : ℝ => Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) :=
            Complex.continuous_exp.comp
              (((Complex.continuous_ofReal.comp (continuous_id.div_const 2)).neg).mul continuous_const)
          have ht : Tendsto (fun ε : ℝ => Complex.exp (-((ε / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))
              (𝓝[>] 0) (𝓝 (Complex.exp (-((0 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2))) :=
            (hc.tendsto 0).mono_left nhdsWithin_le_nhds
          simpa using ht
        have hmul := (tendsto_const_nhds (x := Complex.exp (-Complex.I * (t : ℂ) * (z : ℂ)))).mul h0
        have hmul2 := hmul.mul (tendsto_const_nhds (x := charFun μ t))
        simpa using hmul2
    have hre := ((Complex.continuous_re.tendsto _).comp htend).const_mul (2 * Real.pi)⁻¹
    refine hre.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (gaussMollify_eq_fourier μ (Set.mem_Ioi.mp hε) z).symm
  -- Step 3: Nonnegativity of invFourierDensity μ
  have hnonneg : ∀ z : ℝ, 0 ≤ invFourierDensity μ z := fun z =>
    ge_of_tendsto (hmoll_tendsto z) (eventually_nhdsWithin_of_forall fun ε hε => gaussMollify_nonneg μ hε z)
  -- Step 4: For every s ∈ ℝ and δ > 0, ∫ z, exp(i s z) exp(-δ z^2 / 2) f(z) dz = ∫ y, exp(i s y) exp(-δ y^2 / 2) dμ(y)
  have htest : ∀ (s δ : ℝ), 0 < δ →
      ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ) =
      ∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
        ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) ∂μ :=
    fun s δ hδ => invFourierDensity_test_eq μ hφ hmoll_le hmoll_tendsto s δ hδ
  -- Step 5: Integrability of invFourierDensity μ via monotone convergence at s = 0
  have hint_f : Integrable (invFourierDensity μ) volume := by
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hlint_eq : ∫⁻ z, ‖invFourierDensity μ z‖ₑ = ∫⁻ z, ENNReal.ofReal (invFourierDensity μ z) :=
      lintegral_congr fun z => Real.enorm_eq_ofReal (hnonneg z)
    rw [hlint_eq]
    -- Use monotone convergence with δ_n = 1 / (n + 1)
    let g : ℕ → ℝ → ENNReal := fun n z =>
      ENNReal.ofReal (Real.exp (-(1 / (2 * ((n : ℝ) + 1))) * z ^ 2) * invFourierDensity μ z)
    have hg_meas : ∀ n, Measurable (g n) := fun n => by
      dsimp [g]; exact ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous _).measurable.mul hcont.measurable)
    have hg_mono : Monotone g := by
      intro m n hmn z
      dsimp [g]
      apply ENNReal.ofReal_le_ofReal
      refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (hnonneg z)
      have hm_pos : (0 : ℝ) < 2 * ((m : ℝ) + 1) := by positivity
      have hmn_r : 2 * ((m : ℝ) + 1) ≤ 2 * ((n : ℝ) + 1) := by
        have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        linarith
      have hinv : 1 / (2 * ((n : ℝ) + 1)) ≤ 1 / (2 * ((m : ℝ) + 1)) :=
        one_div_le_one_div_of_le hm_pos hmn_r
      nlinarith [sq_nonneg z]
    have hg_tend : ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (ENNReal.ofReal (invFourierDensity μ z))) := by
      intro z
      dsimp [g]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have h0 : Tendsto (fun n : ℕ => -(1 / (2 * ((n : ℝ) + 1))) * z ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 * ((n : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop
            (((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num))
        simpa using (h1.neg).mul_const (z ^ 2)
      simpa using ((Real.continuous_exp.tendsto 0).comp h0).mul_const (invFourierDensity μ z)
    have hsup := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
      (fun n => (hg_meas n).aemeasurable)
      (Eventually.of_forall fun z => fun m n hmn => hg_mono hmn z) (Eventually.of_forall hg_tend)
    have hle_mu : ∀ n : ℕ, ∫⁻ z, g n z ≤ μ Set.univ := by
      intro n
      have hδ : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have h_int_gn : Integrable (fun z => Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z) volume := by
        have hbd : ∀ z, ‖Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z‖ ≤
            Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * M := fun z => by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg z))]
          exact mul_le_mul_of_nonneg_left (le_of_tendsto (hmoll_tendsto z)
            (eventually_nhdsWithin_of_forall fun ε hε => hmoll_le hε z)) (Real.exp_pos _).le
        exact ((integrable_exp_neg_mul_sq (half_pos hδ)).mul_const M).mono'
          ((by fun_prop : Continuous _).mul hcont).aestronglyMeasurable (Eventually.of_forall hbd)
      have h_int_rhs : Integrable (fun y : ℝ => Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2)) μ := by
        refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous _).aestronglyMeasurable
          (Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
      have ht_real : ∫ z : ℝ, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z =
          ∫ y : ℝ, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2) ∂μ := by
        have ht0 := htest 0 (1 / ((n : ℝ) + 1)) hδ
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at ht0
        have hl := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM h_int_gn
        have hr := ContinuousLinearMap.integral_comp_comm Complex.ofRealCLM h_int_rhs
        have heqC : ((∫ z : ℝ, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ) =
            ((∫ y : ℝ, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2) ∂μ : ℝ) : ℂ) := by
          calc _ = ∫ z : ℝ, Complex.ofRealCLM (Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z) := hl.symm
            _ = ∫ y : ℝ, Complex.ofRealCLM (Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2)) ∂μ := ht0
            _ = _ := hr
        exact Complex.ofReal_injective heqC
      have h1 : ∫⁻ z, g n z = ENNReal.ofReal (∫ z, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * z ^ 2) * invFourierDensity μ z) := by
        rw [ofReal_integral_eq_lintegral_ofReal h_int_gn (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le (hnonneg z))]
        refine lintegral_congr fun z => ?_
        dsimp only [g]
        congr 1
        have hcoef : -(1 / (2 * ((n : ℝ) + 1))) * z ^ 2 = -(1 / ((n : ℝ) + 1) / 2) * z ^ 2 := by
          have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
          field_simp [hn]
        rw [hcoef]
      rw [h1, ht_real]
      have h2 : ∫ y, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2) ∂μ ≤ μ.real Set.univ := by
        calc ∫ y, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2) ∂μ
            ≤ ∫ _y, (1 : ℝ) ∂μ := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le)
                (integrable_const 1) (Eventually.of_forall fun y => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
          _ = μ.real Set.univ := by simp
      calc ENNReal.ofReal (∫ y, Real.exp (-(1 / ((n : ℝ) + 1) / 2) * y ^ 2) ∂μ)
          ≤ ENNReal.ofReal (μ.real Set.univ) := ENNReal.ofReal_le_ofReal h2
        _ = μ Set.univ := ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)
    exact lt_of_le_of_lt (le_of_tendsto hsup (Eventually.of_forall hle_mu)) (measure_lt_top μ Set.univ)
  -- Step 6: Equal characteristic functions by letting δ → 0⁺, then Measure.ext_of_charFun
  let ν : Measure ℝ := volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity μ z))
  haveI : IsFiniteMeasure ν := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hlint := hint_f.2
    rw [HasFiniteIntegral] at hlint
    have heq : ∫⁻ z, ENNReal.ofReal (invFourierDensity μ z) = ∫⁻ z, ‖invFourierDensity μ z‖ₑ :=
      lintegral_congr fun z => (Real.enorm_eq_ofReal (hnonneg z)).symm
    rwa [heq]
  have hchar : charFun μ = charFun ν := by
    ext s
    rw [charFun_apply_real, charFun_apply_real]
    have hν_int : ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) ∂ν =
        ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) * ((invFourierDensity μ z : ℝ) : ℂ) := by
      dsimp only [ν]
      have hmeas_f : Measurable (fun z : ℝ => ENNReal.ofReal (invFourierDensity μ z)) :=
        ENNReal.measurable_ofReal.comp hcont.measurable
      rw [integral_withDensity_eq_integral_toReal_smul hmeas_f
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (hnonneg z), Complex.real_smul, mul_comm]
    rw [hν_int]
    have hlimL : Tendsto (fun δ : ℝ =>
        ∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (∫ z : ℝ, Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) * ((invFourierDensity μ z : ℝ) : ℂ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (invFourierDensity μ) ?_ ?_ hint_f ?_
      · filter_upwards [self_mem_nhdsWithin] with δ _
        exact (by fun_prop : Continuous _).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        refine Eventually.of_forall fun z => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (hnonneg z))]
        have hre0 : ((s : ℂ) * (z : ℂ) * Complex.I).re = 0 := by simp
        rw [hre0, Real.exp_zero, one_mul]
        exact mul_le_of_le_one_left (hnonneg z) (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hδ, sq_nonneg z]))
      · refine Eventually.of_forall fun z => ?_
        have hc : Continuous (fun δ : ℝ =>
            Complex.exp ((s : ℂ) * (z : ℂ) * Complex.I) *
            ((Real.exp (-(δ / 2) * z ^ 2) * invFourierDensity μ z : ℝ) : ℂ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlimR : Tendsto (fun δ : ℝ =>
        ∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) *
          ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ) ∂μ)
        (𝓝[>] 0)
        (𝓝 (∫ y : ℝ, Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · filter_upwards [self_mem_nhdsWithin] with δ _
        exact (by fun_prop : Continuous _).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with δ hδ
        refine Eventually.of_forall fun y => ?_
        rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
        have hre0 : ((s : ℂ) * (y : ℂ) * Complex.I).re = 0 := by simp
        rw [hre0, Real.exp_zero, one_mul]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp hδ, sq_nonneg y])
      · refine Eventually.of_forall fun y => ?_
        have hc : Continuous (fun δ : ℝ =>
            Complex.exp ((s : ℂ) * (y : ℂ) * Complex.I) * ((Real.exp (-(δ / 2) * y ^ 2) : ℝ) : ℂ)) := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlimL' := hlimL.congr' (eventually_nhdsWithin_of_forall fun δ hδ => htest s δ hδ)
    exact tendsto_nhds_unique hlimR hlimL'
  exact ⟨hcont, hnonneg, hint_f, Measure.ext_of_charFun hchar⟩

/-! ### Part 2: Application to `digammaMeasure h` (Lemma 4 Complete) -/

/-- Tilted finite measure `dμ_x(z) = exp(x z) dP_Z(z)` for `x ≥ 1`. -/
noncomputable def tiltedDigammaZ (h : DigammaInfDivInput) (x : ℝ) : Measure ℝ :=
  h.P_Z.withDensity (fun z => ENNReal.ofReal (Real.exp (x * z)))

lemma tiltedDigammaZ_isFinite (h : DigammaInfDivInput) {x : ℝ} (hx : 0 ≤ x) :
    IsFiniteMeasure (tiltedDigammaZ h x) := by
  constructor
  unfold tiltedDigammaZ
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have h1 := (h.exp_integrable x hx).2
  rw [HasFiniteIntegral] at h1
  have heq : ∫⁻ z, ENNReal.ofReal (Real.exp (x * z)) ∂h.P_Z = ∫⁻ z, ‖Real.exp (x * z)‖ₑ ∂h.P_Z :=
    lintegral_congr fun z => (Real.enorm_eq_ofReal (Real.exp_pos _).le).symm
  rwa [heq]

lemma charFun_tiltedDigammaZ (h : DigammaInfDivInput) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    charFun (tiltedDigammaZ h x) t =
      Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * Complex.digamma ((x : ℂ) + (t : ℂ) * Complex.I) -
        ((x : ℂ) + (t : ℂ) * Complex.I) + 1) := by
  rw [charFun_apply_real]
  unfold tiltedDigammaZ
  have hmeas_w : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (x * z))) := by fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hmeas_w
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  have hrew : (fun z : ℝ => (ENNReal.ofReal (Real.exp (x * z))).toReal •
      Complex.exp ((t : ℂ) * (z : ℂ) * Complex.I)) =
      (fun z : ℝ => Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * (z : ℂ))) := by
    ext z
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, Complex.ofReal_exp,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [hrew]
  exact h.laplace_eq ((x : ℂ) + (t : ℂ) * Complex.I) (by simp [hx])

lemma integrable_charFun_tiltedDigammaZ (h : DigammaInfDivInput) {x : ℝ} (hx : 1 ≤ x) :
    Integrable (charFun (tiltedDigammaZ h x)) volume := by
  have hx_pos : 0 < x := by linarith
  have hrew : charFun (tiltedDigammaZ h x) = fun t : ℝ =>
      Complex.exp ((1 - x : ℝ) : ℂ) * Complex.exp (((x : ℂ) + (t : ℂ) * Complex.I) * Complex.log (x : ℂ)) *
        Complex.exp (mellinPsi x ((x : ℂ) + (t : ℂ) * Complex.I)) := by
    ext t
    rw [charFun_tiltedDigammaZ h hx_pos t, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; unfold mellinPsi; push_cast; ring
  rw [hrew]
  -- Dominate by exp(1 - x + x log x) * exp(-1/2 + 1/6) * (exp(-(t/√x)^2/4) + exp(-(3/10)|t/√x|))
  have hdom : Integrable (fun t : ℝ =>
      Real.exp (1 - x + x * Real.log x) * Real.exp (-1 / 2 + 1 / 6) *
        (Real.exp (-((t / Real.sqrt x) ^ 2) / 4) + Real.exp (-(3 / 10 : ℝ) * |t / Real.sqrt x|))) volume := by
    have h1 := saddlePhase_dominator_integrable.comp_div (Real.sqrt_pos.mpr hx_pos).ne'
    exact h1.const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun t => ?_)
  · -- AEStronglyMeasurable via continuity of charFun μ_x
    haveI := tiltedDigammaZ_isFinite h hx_pos.le
    rw [← hrew]
    have hcont_cf : Continuous (charFun (tiltedDigammaZ h x)) := by
      have hfun : charFun (tiltedDigammaZ h x) = fun t : ℝ =>
          ∫ y : ℝ, Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I) ∂(tiltedDigammaZ h x) :=
        funext charFun_apply_real
      rw [hfun]
      refine continuous_of_dominated (bound := fun _ => (1 : ℝ)) ?_ ?_ (integrable_const 1) ?_
      · intro t; exact (by fun_prop : Continuous _).aestronglyMeasurable
      · intro t; refine Eventually.of_forall fun y => ?_
        rw [Complex.norm_exp]; simp
      · refine Eventually.of_forall fun y => by fun_prop
    exact hcont_cf.aestronglyMeasurable
  · rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
    have h1 : ((1 - x : ℝ) : ℂ).re = 1 - x := by simp
    have h2 : (((x : ℂ) + (t : ℂ) * Complex.I) * Complex.log (x : ℂ)).re = x * Real.log x := by
      rw [← Complex.ofReal_log hx_pos.le]; simp
    rw [h1, h2, ← Real.exp_add]
    have ht_eq : t = (t / Real.sqrt x) * Real.sqrt x := by
      field_simp [(Real.sqrt_pos.mpr hx_pos).ne']
    have hbd := norm_exp_mellinPsi_le hx (t / Real.sqrt x)
    rw [← ht_eq] at hbd
    have := mul_le_mul_of_nonneg_left hbd (Real.exp_pos (1 - x + x * Real.log x)).le
    linarith

/-- Continuous nonnegative density of `digammaMeasure h` on `(0, ∞)` constructed from `tiltedDigammaZ h 1`. -/
noncomputable def digammaDensity (h : DigammaInfDivInput) (u : ℝ) : ℝ :=
  if 0 < u then
    Real.exp (u - 1) * u⁻¹ * (Real.exp (-Real.log u) * invFourierDensity (tiltedDigammaZ h 1) (Real.log u))
  else 0

/-- **Lemma 4 (Complete Statement):**
    The positive mixing measure `ρ = digammaMeasure h` of Lemma 2(1) is absolutely continuous
    with respect to Lebesgue measure on `(0, ∞)` with a continuous nonnegative density `ρ' = digammaDensity h`
    such that:
    1. `ρ = volume.withDensity (fun u => ENNReal.ofReal (digammaDensity h u))`,
    2. For every `u ≥ 1`, `digammaDensity h u = mellinRhoDensity u` (eq. (12)),
    3. `sup_{u ≥ 1} √u * digammaDensity h u < ∞` and `√u * digammaDensity h u → c_*` as `u → ∞`. -/
theorem lemma4_digamma_density_full (h : DigammaInfDivInput) :
    ContinuousOn (digammaDensity h) (Set.Ioi 0) ∧
    (∀ u : ℝ, 0 ≤ digammaDensity h u) ∧
    digammaMeasure h = volume.withDensity (fun u => ENNReal.ofReal (digammaDensity h u)) ∧
    (∀ u : ℝ, 1 ≤ u → digammaDensity h u = mellinRhoDensity u) ∧
    (∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 1 ≤ u → |Real.sqrt u * digammaDensity h u| ≤ M) ∧
    Tendsto (fun u : ℝ => Real.sqrt u * digammaDensity h u) atTop (nhds cStar) := by
  haveI : IsFiniteMeasure (tiltedDigammaZ h 1) := tiltedDigammaZ_isFinite h zero_le_one
  obtain ⟨hcont1, hnn1, _, hdens1⟩ :=
    measure_eq_withDensity_of_integrable_charFun (tiltedDigammaZ h 1)
      (integrable_charFun_tiltedDigammaZ h le_rfl)
  -- Express P_Z as volume.withDensity p_Z where p_Z(z) = exp(-z) * invFourierDensity (tiltedDigammaZ h 1) z
  let pZ : ℝ → ℝ := fun z => Real.exp (-z) * invFourierDensity (tiltedDigammaZ h 1) z
  have hpZ_cont : Continuous pZ := (by fun_prop : Continuous _).mul hcont1
  have hpZ_nn : ∀ z, 0 ≤ pZ z := fun z => mul_nonneg (Real.exp_pos _).le (hnn1 z)
  have hPZ_eq : h.P_Z = volume.withDensity (fun z => ENNReal.ofReal (pZ z)) := by
    have hrec : h.P_Z = (tiltedDigammaZ h 1).withDensity (fun z => ENNReal.ofReal (Real.exp (-z))) := by
      unfold tiltedDigammaZ
      rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
      have h1 : ((fun z : ℝ => ENNReal.ofReal (Real.exp (1 * z))) *
          (fun z : ℝ => ENNReal.ofReal (Real.exp (-z)))) = 1 := by
        ext z
        simp only [Pi.mul_apply, Pi.one_apply]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        simp
      rw [h1, withDensity_one]
    have hmeas1 : Measurable (fun z : ℝ => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h 1) z)) :=
      ENNReal.measurable_ofReal.comp hcont1.measurable
    have hmeas2 : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-z))) := by fun_prop
    calc h.P_Z = (tiltedDigammaZ h 1).withDensity (fun z => ENNReal.ofReal (Real.exp (-z))) := hrec
      _ = (volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h 1) z))).withDensity
            (fun z => ENNReal.ofReal (Real.exp (-z))) :=
          congrArg (fun m : Measure ℝ => m.withDensity (fun z => ENNReal.ofReal (Real.exp (-z)))) hdens1
      _ = volume.withDensity ((fun z => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h 1) z)) *
            (fun z => ENNReal.ofReal (Real.exp (-z)))) := (withDensity_mul _ hmeas1 hmeas2).symm
      _ = volume.withDensity (fun z => ENNReal.ofReal (pZ z)) := by
          congr 1; ext z; simp only [Pi.mul_apply, pZ]
          rw [← ENNReal.ofReal_mul (hnn1 z), mul_comm]
  -- For any x ≥ 1, pZ equals z ↦ exp(-x z) * invFourierDensity (tiltedDigammaZ h x) z everywhere
  have hpZ_tilt : ∀ {x : ℝ}, 1 ≤ x → ∀ z : ℝ,
      pZ z = Real.exp (-x * z) * invFourierDensity (tiltedDigammaZ h x) z := by
    intro x hx
    haveI := tiltedDigammaZ_isFinite h (by linarith : 0 ≤ x)
    obtain ⟨hcontx, hnnx, _, hdensx⟩ :=
      measure_eq_withDensity_of_integrable_charFun (tiltedDigammaZ h x)
        (integrable_charFun_tiltedDigammaZ h hx)
    have hPZ_x : h.P_Z = volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-x * z) * invFourierDensity (tiltedDigammaZ h x) z)) := by
      have hrec : h.P_Z = (tiltedDigammaZ h x).withDensity (fun z => ENNReal.ofReal (Real.exp (-x * z))) := by
        unfold tiltedDigammaZ
        rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
        have h1 : ((fun z : ℝ => ENNReal.ofReal (Real.exp (x * z))) *
            (fun z : ℝ => ENNReal.ofReal (Real.exp (-x * z)))) = 1 := by
          ext z
          simp only [Pi.mul_apply, Pi.one_apply]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
        rw [h1, withDensity_one]
      have hmeasx1 : Measurable (fun z : ℝ => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h x) z)) :=
        ENNReal.measurable_ofReal.comp hcontx.measurable
      have hmeasx2 : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (-x * z))) := by fun_prop
      calc h.P_Z = (tiltedDigammaZ h x).withDensity (fun z => ENNReal.ofReal (Real.exp (-x * z))) := hrec
        _ = (volume.withDensity (fun z => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h x) z))).withDensity
              (fun z => ENNReal.ofReal (Real.exp (-x * z))) :=
            congrArg (fun m : Measure ℝ => m.withDensity (fun z => ENNReal.ofReal (Real.exp (-x * z)))) hdensx
        _ = volume.withDensity ((fun z => ENNReal.ofReal (invFourierDensity (tiltedDigammaZ h x) z)) *
              (fun z => ENNReal.ofReal (Real.exp (-x * z)))) := (withDensity_mul _ hmeasx1 hmeasx2).symm
        _ = volume.withDensity (fun z => ENNReal.ofReal (Real.exp (-x * z) * invFourierDensity (tiltedDigammaZ h x) z)) := by
            congr 1; ext z; simp only [Pi.mul_apply]
            rw [← ENNReal.ofReal_mul (hnnx z), mul_comm]
    have hae := (withDensity_eq_iff_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp hpZ_cont.measurable).aemeasurable
      (ENNReal.measurable_ofReal.comp ((by fun_prop : Continuous _).mul hcontx).measurable).aemeasurable).mp
      (hPZ_eq.symm.trans hPZ_x)
    have hae_real : pZ =ᵐ[volume] (fun z => Real.exp (-x * z) * invFourierDensity (tiltedDigammaZ h x) z) := by
      filter_upwards [hae] with z hz
      exact (ENNReal.ofReal_eq_ofReal_iff (hpZ_nn z) (mul_nonneg (Real.exp_pos _).le (hnnx z))).mp hz
    exact fun z => congrFun (hpZ_cont.ae_eq_iff_eq volume ((by fun_prop : Continuous _).mul hcontx) |>.mp hae_real) z
  -- 1. Continuity on (0, ∞)
  have hcont_rho : ContinuousOn (digammaDensity h) (Set.Ioi 0) := by
    have hcongr : Set.EqOn (digammaDensity h)
        (fun u => Real.exp (u - 1) * u⁻¹ * pZ (Real.log u)) (Set.Ioi 0) := fun u hu => by
      unfold digammaDensity; rw [if_pos (Set.mem_Ioi.mp hu)]
    rw [continuousOn_congr hcongr]
    intro u hu
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    exact (((by fun_prop : ContinuousAt (fun t => Real.exp (t - 1)) u).mul
      (continuousAt_inv₀ hu_pos.ne')).mul
      (hpZ_cont.continuousAt.comp (Real.continuousAt_log hu_pos.ne'))).continuousWithinAt
  -- 2. Nonnegativity
  have hnn_rho : ∀ u, 0 ≤ digammaDensity h u := fun u => by
    unfold digammaDensity
    split_ifs with hu
    · exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (inv_nonneg.mpr hu.le)) (hpZ_nn _)
    · exact le_rfl
  -- 3. Measure identity ρ = volume.withDensity (ofReal ∘ digammaDensity h)
  have hmeas_eq : digammaMeasure h = volume.withDensity (fun u => ENNReal.ofReal (digammaDensity h u)) := by
    ext s hs
    unfold digammaMeasure
    rw [withDensity_apply _ hs, withDensity_apply _ hs]
    have hm_exp : Measurable (fun z : ℝ => ENNReal.ofReal (Real.exp (Real.exp z - 1))) := by fun_prop
    have hm_pZ : Measurable (fun z : ℝ => ENNReal.ofReal (pZ z)) :=
      ENNReal.measurable_ofReal.comp hpZ_cont.measurable
    rw [setLIntegral_map hs (by fun_prop) Real.measurable_exp]
    rw [hPZ_eq, setLIntegral_withDensity_eq_setLIntegral_mul _ hm_pZ hm_exp (Real.measurable_exp hs)]
    -- Change of variables u = exp z on ℝ → (0, ∞) via lintegral_image_eq_lintegral_abs_deriv_mul
    have hbij := lintegral_image_eq_lintegral_abs_deriv_mul
      (s := Real.exp ⁻¹' s) (f := Real.exp) (f' := Real.exp)
      (Real.measurable_exp hs)
      (fun z _ => (Real.hasDerivAt_exp z).hasDerivWithinAt)
      (fun z₁ _ z₂ _ heq => Real.exp_injective heq)
      (fun u => ENNReal.ofReal (digammaDensity h u))
    have himg : Real.exp '' (Real.exp ⁻¹' s) = s ∩ Set.Ioi 0 := by
      ext u; simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioi]
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨hz, Real.exp_pos z⟩
      · rintro ⟨hu, hpos⟩; exact ⟨Real.log u, by rwa [Real.exp_log hpos], Real.exp_log hpos⟩
    rw [himg] at hbij
    have hcompl_zero : ∫⁻ u in s \ Set.Ioi 0, ENNReal.ofReal (digammaDensity h u) = 0 := by
      refine setLIntegral_eq_zero (hs.diff measurableSet_Ioi) fun u hu => ?_
      have hnot : ¬ (0 < u) := hu.2
      simp [digammaDensity, hnot]
    have hsplit : ∫⁻ u in s, ENNReal.ofReal (digammaDensity h u) =
        ∫⁻ u in s ∩ Set.Ioi 0, ENNReal.ofReal (digammaDensity h u) := by
      have hunion : s = (s ∩ Set.Ioi 0) ∪ (s \ Set.Ioi 0) := (Set.inter_union_diff s (Set.Ioi 0)).symm
      have hdisj : Disjoint (s ∩ Set.Ioi 0) (s \ Set.Ioi 0) :=
        Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
      conv_lhs => rw [hunion]
      rw [lintegral_union (hs.diff measurableSet_Ioi) hdisj, hcompl_zero, add_zero]
    rw [hsplit, hbij]
    refine setLIntegral_congr_fun (Real.measurable_exp hs) (fun z _ => ?_)
    have hexp_pos : 0 < Real.exp z := Real.exp_pos z
    simp only [Pi.mul_apply]
    rw [abs_of_pos hexp_pos, ← ENNReal.ofReal_mul hexp_pos.le,
      ← ENNReal.ofReal_mul (hpZ_nn z)]
    congr 1
    unfold digammaDensity
    rw [if_pos hexp_pos, Real.log_exp]
    have hne : Real.exp z ≠ 0 := hexp_pos.ne'
    dsimp [pZ]
    field_simp [hne]
  -- 4. Equality with mellinRhoDensity u for u ≥ 1
  have heq_mellin : ∀ u : ℝ, 1 ≤ u → digammaDensity h u = mellinRhoDensity u := by
    intro u hu
    have hu_pos : 0 < u := by linarith
    unfold digammaDensity
    rw [if_pos hu_pos]
    change Real.exp (u - 1) * u⁻¹ * pZ (Real.log u) = mellinRhoDensity u
    rw [hpZ_tilt hu (Real.log u)]
    unfold invFourierDensity mellinRhoDensity
    have hscale : Real.exp (u - 1) * u⁻¹ * Real.exp (-u * Real.log u) * (2 * Real.pi)⁻¹ =
        (2 * Real.pi * u)⁻¹ * Real.exp (u - 1 - u * Real.log u) := by
      have hexp : Real.exp (u - 1) * Real.exp (-u * Real.log u) = Real.exp (u - 1 - u * Real.log u) := by
        rw [← Real.exp_add]; congr 1; ring
      calc Real.exp (u - 1) * u⁻¹ * Real.exp (-u * Real.log u) * (2 * Real.pi)⁻¹
          = (u⁻¹ * (2 * Real.pi)⁻¹) * (Real.exp (u - 1) * Real.exp (-u * Real.log u)) := by ring
        _ = (2 * Real.pi * u)⁻¹ * Real.exp (u - 1 - u * Real.log u) := by rw [hexp]; field_simp [hu_pos.ne', Real.pi_pos.ne']
    have hmul_int : Real.exp (u - 1 - u * Real.log u) *
        (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) * charFun (tiltedDigammaZ h u) t).re =
        (∫ t : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I))).re := by
      have h1 : Real.exp (u - 1 - u * Real.log u) *
          (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) * charFun (tiltedDigammaZ h u) t).re =
          (((Real.exp (u - 1 - u * Real.log u) : ℝ) : ℂ) *
            ∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) * charFun (tiltedDigammaZ h u) t).re := by
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [h1, ← integral_const_mul]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [charFun_tiltedDigammaZ h hu_pos t, Complex.ofReal_exp, ← mul_assoc,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      unfold mellinPsi
      rw [← Complex.ofReal_log hu_pos.le]
      push_cast; ring
    calc Real.exp (u - 1) * u⁻¹ * (Real.exp (-u * Real.log u) *
            ((2 * Real.pi)⁻¹ * (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) *
              charFun (tiltedDigammaZ h u) t).re))
        = (Real.exp (u - 1) * u⁻¹ * Real.exp (-u * Real.log u) * (2 * Real.pi)⁻¹) *
            (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) *
              charFun (tiltedDigammaZ h u) t).re := by ring
      _ = (2 * Real.pi * u)⁻¹ * (Real.exp (u - 1 - u * Real.log u) *
            (∫ t : ℝ, Complex.exp (-Complex.I * (t : ℂ) * (Real.log u : ℂ)) *
              charFun (tiltedDigammaZ h u) t).re) := by rw [hscale]; ring
      _ = (2 * Real.pi * u)⁻¹ * (∫ t : ℝ, Complex.exp (mellinPsi u ((u : ℂ) + (t : ℂ) * Complex.I))).re := by
          rw [hmul_int]
  -- 5 & 6. Boundedness and limit from MellinAsymptotics.lean
  refine ⟨hcont_rho, hnn_rho, hmeas_eq, heq_mellin, ?_, ?_⟩
  · obtain ⟨M, hM, hbd⟩ := mellinRhoDensity_mul_sqrt_bdd
    exact ⟨M, hM, fun u hu => by rw [heq_mellin u hu]; exact hbd u hu⟩
  · refine tendsto_sqrt_mul_mellinRhoDensity_atTop.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    rw [heq_mellin u hu]

end InfoTheory.PaperProofs.PoissonChannelSupportBounds
