import Mathlib
import InfoTheory.PaperProofs.GaussianWiretapHelperJammerSupport.Params

/-!
# Lemma 3: Exact Gaussian Information-Density MGF

Self-contained first-principles proof of Lemma 3 (`lem:gauss-mgf`, Appendix A of `main.tex`):
for independent `U ~ N(0, σ_U²)` and `W ~ N(0, σ_W²)` (`σ_U, σ_W > 0`), `E = U + W`,
`γ = σ_U² / σ_W²`, and `ι(U; E) = ln(p_{E|U}(E | U) / p_E(E))`:

* `lemma3_gauss_mgf`: for `|s| < √(1 + 1 / γ)`,
  `E[exp(s * ι(U; E))] = (1 + γ)^(s / 2) * (1 - s² * γ / (1 + γ))^(-1 / 2)`.
* `lemma3_gauss_mgf_deriv`: `ψ(s) := ln E[exp(s * ι(U; E))]` has derivative
  `ψ'(0) = (1/2) ln(1 + γ) = C(γ)`.
-/

noncomputable section

open Real MeasureTheory Filter Topology

namespace InfoTheory.PaperProofs.GaussianWiretapHelperJammer

/-- 1D centered Gaussian PDF with variance `v > 0`. -/
def gaussPdf (v x : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-x ^ 2 / (2 * v))

/-- Gaussian information density `ι(u; u + w) = ln(p_{E|U}(u+w | u) / p_E(u+w))`
for independent `U ~ N(0, σ_U²)`, `W ~ N(0, σ_W²)`, `E = U + W`. -/
def gaussInfoDensity (σU σW u w : ℝ) : ℝ :=
  Real.log (gaussPdf (σW ^ 2) w / gaussPdf (σU ^ 2 + σW ^ 2) (u + w))

/-- Closed-form expression for the Gaussian information density. -/
lemma gaussInfoDensity_eq {σU σW : ℝ} (hU : 0 < σU) (hW : 0 < σW) (u w : ℝ) :
    gaussInfoDensity σU σW u w =
      (1 / 2) * Real.log (1 + σU ^ 2 / σW ^ 2) +
        (u + w) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - w ^ 2 / (2 * σW ^ 2) := by
  unfold gaussInfoDensity gaussPdf
  have hW2 : 0 < σW ^ 2 := sq_pos_of_pos hW
  have hUW2 : 0 < σU ^ 2 + σW ^ 2 := by positivity
  have h1 : 0 < Real.sqrt (2 * Real.pi * σW ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt (2 * Real.pi * (σU ^ 2 + σW ^ 2)) := Real.sqrt_pos.mpr (by positivity)
  have hratio : (Real.sqrt (2 * Real.pi * σW ^ 2))⁻¹ * Real.exp (-w ^ 2 / (2 * σW ^ 2)) /
      ((Real.sqrt (2 * Real.pi * (σU ^ 2 + σW ^ 2)))⁻¹ *
        Real.exp (-(u + w) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)))) =
      Real.sqrt (1 + σU ^ 2 / σW ^ 2) *
        Real.exp ((u + w) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - w ^ 2 / (2 * σW ^ 2)) := by
    have hsq : Real.sqrt (2 * Real.pi * (σU ^ 2 + σW ^ 2)) / Real.sqrt (2 * Real.pi * σW ^ 2) =
        Real.sqrt (1 + σU ^ 2 / σW ^ 2) := by
      rw [← Real.sqrt_div (by positivity)]
      congr 1
      field_simp [hW2.ne']
      ring
    rw [← hsq]
    have hexp_div : Real.exp (-w ^ 2 / (2 * σW ^ 2)) /
        Real.exp (-(u + w) ^ 2 / (2 * (σU ^ 2 + σW ^ 2))) =
        Real.exp ((u + w) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - w ^ 2 / (2 * σW ^ 2)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [← hexp_div]
    field_simp [h1.ne', h2.ne', (Real.exp_pos _).ne']
  rw [hratio, Real.log_mul (Real.sqrt_pos.mpr (by positivity)).ne' (Real.exp_pos _).ne',
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

/-- Helper: shifted 1D Gaussian integral `∫ y, exp(-a * (y - m)^2) = √(π / a)` for `a > 0`. -/
lemma integral_exp_neg_mul_sq_sub {a : ℝ} (m : ℝ) :
    ∫ y : ℝ, Real.exp (-a * (y - m) ^ 2) = Real.sqrt (Real.pi / a) := by
  have hshift := integral_sub_right_eq_self (μ := volume) (fun y : ℝ => Real.exp (-a * y ^ 2)) m
  rw [hshift]
  exact integral_gaussian a

/-- **Lemma 3 (`lem:gauss-mgf`, eq. (19))**: Exact Gaussian information-density MGF.
For `σ_U, σ_W > 0`, `γ = σ_U² / σ_W²`, and `|s| < √(1 + 1 / γ)`,
`∫ u, ∫ w, exp(s * ι(u; u+w)) * p_U(u) * p_W(w) = (1 + γ)^(s/2) * (1 - s² γ / (1 + γ))^(-1/2)`. -/
theorem lemma3_gauss_mgf {σU σW s : ℝ} (hU : 0 < σU) (hW : 0 < σW)
    (hs : |s| < Real.sqrt (1 + 1 / (σU ^ 2 / σW ^ 2))) :
    ∫ u : ℝ, ∫ w : ℝ,
      Real.exp (s * gaussInfoDensity σU σW u w) * gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w =
      (1 + σU ^ 2 / σW ^ 2) ^ (s / 2) *
        (1 - s ^ 2 * ((σU ^ 2 / σW ^ 2) / (1 + σU ^ 2 / σW ^ 2))) ^ (-(1 / 2 : ℝ)) := by
  set γ : ℝ := σU ^ 2 / σW ^ 2 with hγ_def
  have hγ : 0 < γ := by positivity
  have h1γ : 0 < 1 + γ := by linarith
  set ρ2 : ℝ := γ / (1 + γ) with hρ2_def
  have hρ2_pos : 0 < ρ2 := by positivity
  have hρ2_lt1 : ρ2 < 1 := by rw [div_lt_one h1γ]; linarith
  have hs2ρ2 : s ^ 2 * ρ2 < 1 := by
    have hsq : |s| ^ 2 < (Real.sqrt (1 + 1 / γ)) ^ 2 := by
      exact sq_lt_sq₀ (abs_nonneg s) (Real.sqrt_nonneg _) |>.mpr hs
    rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq
    have hinv : 1 + 1 / γ = 1 / ρ2 := by
      simp only [hρ2_def]
      field_simp [hγ.ne', h1γ.ne']
      ring
    rw [hinv] at hsq
    exact (lt_div_iff₀ hρ2_pos).mp hsq
  have ha_pos : 0 < 1 + s * ρ2 := by
    have h1 : (s * ρ2) ^ 2 = (s ^ 2 * ρ2) * ρ2 := by ring
    have h2 : (s * ρ2) ^ 2 < 1 := by nlinarith
    nlinarith [sq_nonneg (s * ρ2 + 1)]
  have hdet_pos : 0 < 1 - s ^ 2 * ρ2 := by linarith
  -- Step 1: Change variables u = σU * x, w = σW * y
  have hinner : ∀ x : ℝ,
      ∫ y : ℝ,
        Real.exp (s * gaussInfoDensity σU σW (σU * x) (σW * y)) *
          gaussPdf (σU ^ 2) (σU * x) * gaussPdf (σW ^ 2) (σW * y) * (σU * σW) =
      (1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ *
        Real.exp (-(1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)) * x ^ 2) *
        Real.sqrt (2 * Real.pi / (1 + s * ρ2)) := by
    intro x
    set a : ℝ := 1 + s * ρ2
    set b : ℝ := s * σU * σW / (σU ^ 2 + σW ^ 2)
    have hUW : 0 < σU ^ 2 + σW ^ 2 := by positivity
    have hpoint : ∀ y : ℝ,
        Real.exp (s * gaussInfoDensity σU σW (σU * x) (σW * y)) *
          gaussPdf (σU ^ 2) (σU * x) * gaussPdf (σW ^ 2) (σW * y) * (σU * σW) =
        ((1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ *
          Real.exp (-(1 - s ^ 2 * ρ2) / (2 * a) * x ^ 2)) *
          Real.exp (-(a / 2) * (y - (b / a) * x) ^ 2) := by
      intro y
      rw [gaussInfoDensity_eq hU hW (σU * x) (σW * y)]
      unfold gaussPdf
      have hsqrtU : Real.sqrt (2 * Real.pi * σU ^ 2) = Real.sqrt (2 * Real.pi) * σU := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hU.le]
      have hsqrtW : Real.sqrt (2 * Real.pi * σW ^ 2) = Real.sqrt (2 * Real.pi) * σW := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hW.le]
      rw [hsqrtU, hsqrtW]
      have h2pi_pos : 0 < 2 * Real.pi := by positivity
      have hsqrt2pi : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
        Real.mul_self_sqrt h2pi_pos.le
      have hpref : (Real.sqrt (2 * Real.pi) * σU)⁻¹ * (Real.sqrt (2 * Real.pi) * σW)⁻¹ *
          (σU * σW) = (2 * Real.pi)⁻¹ := by
        have hsqne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr h2pi_pos).ne'
        field_simp [hsqne, hU.ne', hW.ne']
        rw [Real.sq_sqrt h2pi_pos.le]
      have hrpow : (1 + γ) ^ (s / 2) = Real.exp (s * ((1 / 2) * Real.log (1 + γ))) := by
        rw [Real.rpow_def_of_pos h1γ]
        congr 1; ring
      -- Combine all exponentials
      have hexp :
          s * ((1 / 2) * Real.log (1 + γ) +
            (σU * x + σW * y) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - (σW * y) ^ 2 / (2 * σW ^ 2)) +
          (-(σU * x) ^ 2 / (2 * σU ^ 2)) + (-(σW * y) ^ 2 / (2 * σW ^ 2)) =
          s * ((1 / 2) * Real.log (1 + γ)) +
          (-(1 - s ^ 2 * ρ2) / (2 * a) * x ^ 2) +
          (-(a / 2) * (y - (b / a) * x) ^ 2) := by
        have hρ2_eq : ρ2 = σU ^ 2 / (σU ^ 2 + σW ^ 2) := by
          simp only [hρ2_def, hγ_def]
          field_simp [hW.ne', hUW.ne']
          ring
        have hb2 : b ^ 2 = s ^ 2 * ρ2 * (1 - ρ2) := by
          dsimp only [b]; rw [hρ2_eq]
          field_simp [hUW.ne']; ring
        have hcomp : -(1 - s ^ 2 * ρ2) / (2 * a) * x ^ 2 + -(a / 2) * (y - b / a * x) ^ 2 =
            -(1 - s * ρ2) / 2 * x ^ 2 + b * x * y - a / 2 * y ^ 2 := by
          have h1 : -(a / 2) * (y - b / a * x) ^ 2 =
              -(a / 2) * y ^ 2 + b * x * y - b ^ 2 / (2 * a) * x ^ 2 := by
            field_simp [ha_pos.ne']; ring
          rw [h1]
          have h2 : -(1 - s ^ 2 * ρ2) / (2 * a) - b ^ 2 / (2 * a) = -(1 - s * ρ2) / 2 := by
            rw [hb2]
            have ha_def : a = 1 + s * ρ2 := rfl
            field_simp [ha_pos.ne']
            rw [ha_def]; ring
          linear_combination x ^ 2 * h2
        rw [add_assoc (s * ((1 / 2) * Real.log (1 + γ))), hcomp]
        have hlhs : s * ((σU * x + σW * y) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - (σW * y) ^ 2 / (2 * σW ^ 2)) +
            -(σU * x) ^ 2 / (2 * σU ^ 2) + -(σW * y) ^ 2 / (2 * σW ^ 2) =
            -(1 - s * ρ2) / 2 * x ^ 2 + b * x * y - a / 2 * y ^ 2 := by
          have ha_def : a = 1 + s * ρ2 := rfl
          rw [ha_def]; dsimp only [b]; rw [hρ2_eq]
          field_simp [hU.ne', hW.ne', hUW.ne']; ring
        linarith
      calc
        Real.exp (s * ((1 / 2) * Real.log (1 + γ) +
            (σU * x + σW * y) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - (σW * y) ^ 2 / (2 * σW ^ 2))) *
          ((Real.sqrt (2 * Real.pi) * σU)⁻¹ * Real.exp (-(σU * x) ^ 2 / (2 * σU ^ 2))) *
          ((Real.sqrt (2 * Real.pi) * σW)⁻¹ * Real.exp (-(σW * y) ^ 2 / (2 * σW ^ 2))) *
          (σU * σW)
          = ((Real.sqrt (2 * Real.pi) * σU)⁻¹ * (Real.sqrt (2 * Real.pi) * σW)⁻¹ * (σU * σW)) *
            Real.exp (s * ((1 / 2) * Real.log (1 + γ) +
              (σU * x + σW * y) ^ 2 / (2 * (σU ^ 2 + σW ^ 2)) - (σW * y) ^ 2 / (2 * σW ^ 2)) +
              (-(σU * x) ^ 2 / (2 * σU ^ 2)) + (-(σW * y) ^ 2 / (2 * σW ^ 2))) := by
            rw [Real.exp_add, Real.exp_add]; ring
        _ = (2 * Real.pi)⁻¹ *
            Real.exp (s * ((1 / 2) * Real.log (1 + γ)) +
              (-(1 - s ^ 2 * ρ2) / (2 * a) * x ^ 2) +
              (-(a / 2) * (y - (b / a) * x) ^ 2)) := by
            rw [hpref, hexp]
        _ = ((1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ *
              Real.exp (-(1 - s ^ 2 * ρ2) / (2 * a) * x ^ 2)) *
              Real.exp (-(a / 2) * (y - (b / a) * x) ^ 2) := by
            rw [Real.exp_add, Real.exp_add, ← hrpow]; ring
    simp_rw [hpoint, integral_const_mul]
    rw [integral_exp_neg_mul_sq_sub ((b / a) * x)]
    have hdiv : Real.pi / (a / 2) = 2 * Real.pi / a := by field_simp
    rw [hdiv]
  -- Step 2: Change variables in the outer integral and inner integral
  have hcv : ∫ u : ℝ, ∫ w : ℝ,
        Real.exp (s * gaussInfoDensity σU σW u w) * gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w =
      ∫ x : ℝ, ∫ y : ℝ,
        Real.exp (s * gaussInfoDensity σU σW (σU * x) (σW * y)) *
          gaussPdf (σU ^ 2) (σU * x) * gaussPdf (σW ^ 2) (σW * y) * (σU * σW) := by
    have h1 : ∀ u : ℝ,
        ∫ w : ℝ,
          Real.exp (s * gaussInfoDensity σU σW u w) * gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w =
        ∫ y : ℝ,
          Real.exp (s * gaussInfoDensity σU σW u (σW * y)) * gaussPdf (σU ^ 2) u *
            gaussPdf (σW ^ 2) (σW * y) * σW := by
      intro u
      have hsub := Measure.integral_comp_mul_left
        (fun w : ℝ => Real.exp (s * gaussInfoDensity σU σW u w) *
          gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w) σW
      simp only [smul_eq_mul, abs_inv, abs_of_pos hW] at hsub
      have hmul : σW * (σW⁻¹ * ∫ w : ℝ, Real.exp (s * gaussInfoDensity σU σW u w) *
          gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w) =
          ∫ w : ℝ, Real.exp (s * gaussInfoDensity σU σW u w) *
            gaussPdf (σU ^ 2) u * gaussPdf (σW ^ 2) w := by
        rw [← mul_assoc, mul_inv_cancel₀ hW.ne', one_mul]
      rw [← hmul, ← hsub, ← integral_const_mul]
      congr 1; ext y; ring
    simp_rw [h1]
    have hsub2 := Measure.integral_comp_mul_left
      (fun u : ℝ => ∫ y : ℝ,
        Real.exp (s * gaussInfoDensity σU σW u (σW * y)) * gaussPdf (σU ^ 2) u *
          gaussPdf (σW ^ 2) (σW * y) * σW) σU
    simp only [smul_eq_mul, abs_inv, abs_of_pos hU] at hsub2
    have hmul2 : σU * (σU⁻¹ * ∫ u : ℝ, ∫ y : ℝ,
        Real.exp (s * gaussInfoDensity σU σW u (σW * y)) * gaussPdf (σU ^ 2) u *
          gaussPdf (σW ^ 2) (σW * y) * σW) =
        ∫ u : ℝ, ∫ y : ℝ,
          Real.exp (s * gaussInfoDensity σU σW u (σW * y)) * gaussPdf (σU ^ 2) u *
            gaussPdf (σW ^ 2) (σW * y) * σW := by
      rw [← mul_assoc, mul_inv_cancel₀ hU.ne', one_mul]
    rw [← hmul2, ← hsub2, ← integral_const_mul]
    congr 1; ext x
    rw [← integral_const_mul]
    congr 1; ext y; ring
  rw [hcv]
  simp_rw [hinner]
  -- Pull constants out of x-integral
  have hpull : (fun x : ℝ =>
      (1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ *
        Real.exp (-(1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)) * x ^ 2) *
        Real.sqrt (2 * Real.pi / (1 + s * ρ2))) =
      fun x : ℝ =>
        ((1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / (1 + s * ρ2))) *
          Real.exp (-((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2))) * x ^ 2) := by
    ext x
    rw [show -(1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)) * x ^ 2 =
      -((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2))) * x ^ 2 by ring]
    ring
  rw [hpull, integral_const_mul]
  have hcoeff_pos : 0 < (1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)) := by positivity
  rw [integral_gaussian ((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)))]
  -- Simplify (2π)⁻¹ * √(2π / a) * √(π / ((1 - s² ρ2) / (2a))) = (1 - s² ρ2)^(-1/2)
  have hsimp : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / (1 + s * ρ2)) *
      Real.sqrt (Real.pi / ((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)))) =
      (1 - s ^ 2 * ρ2) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_assoc, ← Real.sqrt_mul (by positivity)]
    have hprod : 2 * Real.pi / (1 + s * ρ2) * (Real.pi / ((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2)))) =
        (2 * Real.pi) ^ 2 / (1 - s ^ 2 * ρ2) := by
      field_simp [ha_pos.ne', hdet_pos.ne']
    rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi)]
    rw [Real.rpow_neg hdet_pos.le, ← Real.sqrt_eq_rpow]
    field_simp [(by positivity : (2 * Real.pi) ≠ 0), (Real.sqrt_pos.mpr hdet_pos).ne']
  calc
    (1 + γ) ^ (s / 2) * (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / (1 + s * ρ2)) *
        Real.sqrt (Real.pi / ((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2))))
      = (1 + γ) ^ (s / 2) * ((2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / (1 + s * ρ2)) *
        Real.sqrt (Real.pi / ((1 - s ^ 2 * ρ2) / (2 * (1 + s * ρ2))))) := by ring
    _ = (1 + γ) ^ (s / 2) * (1 - s ^ 2 * ρ2) ^ (-(1 / 2 : ℝ)) := by rw [hsimp]

/-- Log-MGF `ψ(s) = ln E[exp(s * ι(U; E))]` for Gaussian `U ~ N(0, σ_U²)`, `W ~ N(0, σ_W²)`. -/
def gaussLogMGF (γ s : ℝ) : ℝ :=
  Real.log ((1 + γ) ^ (s / 2) * (1 - s ^ 2 * (γ / (1 + γ))) ^ (-(1 / 2 : ℝ)))

/-- **Lemma 3 (derivative at `s = 0`)**: `ψ'(0) = (1/2) ln(1 + γ) = C(γ)`. -/
theorem lemma3_gauss_mgf_deriv {γ : ℝ} (hγ : 0 < γ) :
    HasDerivAt (gaussLogMGF γ) (C γ) 0 := by
  have h1γ : 0 < 1 + γ := by linarith
  -- Rewrite gaussLogMGF γ s = (s/2) ln(1+γ) - (1/2) ln(1 - s² γ/(1+γ)) near s = 0
  have heq : gaussLogMGF γ =ᶠ[nhds 0]
      fun s => (s / 2) * Real.log (1 + γ) - (1 / 2) * Real.log (1 - s ^ 2 * (γ / (1 + γ))) := by
    have hopen : IsOpen {s : ℝ | 0 < 1 - s ^ 2 * (γ / (1 + γ))} :=
      isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) ∈ {s : ℝ | 0 < 1 - s ^ 2 * (γ / (1 + γ))})]
      with s hs
    unfold gaussLogMGF
    rw [Real.log_mul (Real.rpow_pos_of_pos h1γ _).ne' (Real.rpow_pos_of_pos hs _).ne',
      Real.log_rpow h1γ, Real.log_rpow hs]
    ring
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hd1 : HasDerivAt (fun s : ℝ => (s / 2) * Real.log (1 + γ))
      ((1 / 2) * Real.log (1 + γ)) 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const (Real.log (1 + γ))
    simpa using h
  have hd2 : HasDerivAt (fun s : ℝ => (1 / 2) * Real.log (1 - s ^ 2 * (γ / (1 + γ)))) 0 0 := by
    have hinner : HasDerivAt (fun s : ℝ => 1 - s ^ 2 * (γ / (1 + γ))) 0 0 := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2 * (γ / (1 + γ))) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (γ / (1 + γ))
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq using 1
      ring
    have hlog := hinner.log (by norm_num : (1 - (0 : ℝ) ^ 2 * (γ / (1 + γ))) ≠ 0)
    have hmul := hlog.const_mul (1 / 2 : ℝ)
    simpa using hmul
  convert hd1.sub hd2 using 1
  unfold C; ring

end InfoTheory.PaperProofs.GaussianWiretapHelperJammer
