import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.NoncommKL
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.CommutingSharp
import Mathlib.MeasureTheory.Integral.Gamma

/-! # Collapse of quadratic Wasserstein stability (Theorem 3) -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module Filter
open scoped ENNReal RealInnerProductSpace Topology

/-! ### Norms as real numbers -/

section Norms
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem eLpNorm_two_ofReal {f : Ω → ℝ} (hf : AEStronglyMeasurable f μ)
    (h : Integrable (fun x => f x ^ 2) μ) :
    eLpNorm f 2 μ = ENNReal.ofReal √(∫ x, f x ^ 2 ∂μ) := by
  rw [eLpNorm_two_eq hf, Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg
    (integral_nonneg fun x => sq_nonneg _) (by norm_num),
    ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun x => sq_nonneg _)]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), rpow_two,
    sq_abs]

theorem eLpNorm_one_ofReal {f : Ω → ℝ} (h : Integrable f μ) :
    eLpNorm f 1 μ = ENNReal.ofReal (∫ x, |f x| ∂μ) := by
  rw [eLpNorm_one_eq_lintegral_eNorm h.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal h.abs (ae_of_all _ fun x => abs_nonneg _)]
  exact lintegral_congr fun x => enorm_eq_ofReal_abs _

end Norms

/-! ### One-dimensional Gaussian moments -/

theorem stdGaussian_real : stdGaussian ℝ = gaussianReal 0 1 := by
  have h := stdGaussian_map_inner (V := ℝ) 1
  have h1 : (fun x : ℝ => ⟪(1 : ℝ), x⟫) = id := by ext x; simp
  rw [h1, Measure.map_id] at h
  simpa using h

/-- `E|G| = √(2/π)`. -/
theorem integral_abs_gaussian : ∫ x : ℝ, |x| ∂(gaussianReal 0 1) = √(2 / π) := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num)]
  have h1 : ∀ x : ℝ, gaussianPDFReal 0 1 x • |x| =
      (√(2 * π))⁻¹ * (|x| ^ (1 : ℝ) * exp (-(1 / 2) * |x| ^ (2 : ℝ))) := fun x => by
    rw [gaussianPDFReal, smul_eq_mul, rpow_one, rpow_two, sq_abs]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    rw [show -x ^ 2 / 2 = -(1 / 2) * x ^ 2 by ring]
    ring
  have h2 : ∫ x in Set.Ioi (0 : ℝ), x ^ (1 : ℝ) * exp (-(1 / 2) * x ^ (2 : ℝ)) = 1 := by
    rw [integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num),
      show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Gamma_one,
      show -((1 : ℝ) + 1) / 2 = -1 by norm_num, rpow_neg_one]
    norm_num
  simp_rw [h1]
  rw [integral_const_mul, integral_comp_abs (f := fun x => x ^ (1 : ℝ) * exp (-(1 / 2) * x ^ (2 : ℝ))),
    h2, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
  have hs : √(2 * π) * √(2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
  have h0 : √(2 * π) ≠ 0 := by positivity
  have : ((√(2 * π))⁻¹ * (2 * 1)) * ((√(2 * π))⁻¹ * (2 * 1)) = 4 * (√(2 * π) * √(2 * π))⁻¹ := by
    field_simp; norm_num
  rw [this, hs]
  field_simp
  norm_num

theorem integrable_abs_gaussianReal (m : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => x) (gaussianReal m v) := IsGaussian.integrable_id

theorem integrable_sq_gaussianReal (m : ℝ) (v : NNReal) :
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal m v) := by
  have h : MemLp (id : ℝ → ℝ) 2 (gaussianReal m v) := IsGaussian.memLp_two_id
  exact h.integrable_sq

theorem integral_sq_gaussianReal (m : ℝ) (v : NNReal) :
    ∫ x, x ^ 2 ∂(gaussianReal m v) = m ^ 2 + v := by
  have h1 := variance_id_gaussianReal (μ := m) (v := v)
  have h2 := variance_eq_sub (μ := gaussianReal m v) (X := id) IsGaussian.memLp_two_id
  rw [h1] at h2
  simp only [Pi.pow_apply, id_eq, integral_id_gaussianReal] at h2
  linarith

/-- First moment lower bound for a real Gaussian: `√(m² + σ²) ≤ (1 + κ⁻¹) E|X|`,
`κ = √(2/π)`. -/
theorem gaussian_rms_le (m : ℝ) (v : NNReal) :
    √(∫ x, x ^ 2 ∂(gaussianReal m v)) ≤
      (1 + (√(2 / π))⁻¹) * ∫ x, |x| ∂(gaussianReal m v) := by
  have hκ : 0 < √(2 / π) := by positivity
  have h1 : |m| ≤ ∫ x, |x| ∂(gaussianReal m v) := by
    have := abs_integral_le_integral_abs (μ := gaussianReal m v) (f := fun x => x)
    rwa [integral_id_gaussianReal] at this
  have hσ : 0 ≤ √(v : ℝ) := Real.sqrt_nonneg _
  have h2 : √(v : ℝ) * √(2 / π) ≤ ∫ x, |x| ∂(gaussianReal m v) := by
    have hmap : ∀ s : ℝ, s ^ 2 = v → gaussianReal m v = (gaussianReal 0 1).map (fun x => s * x + m) := by
      intro s hs
      obtain ⟨q, hq⟩ : ∃ q : NNReal, q = ⟨s ^ 2, sq_nonneg s⟩ := ⟨_, rfl⟩
      have e1 : (gaussianReal 0 1).map (fun x => s * x) = gaussianReal (s * 0) (q * 1) := by
        rw [hq]; exact gaussianReal_map_const_mul s
      have e2 := gaussianReal_map_add_const (μ := s * 0) (v := q * 1) m
      rw [← e1, Measure.map_map (by fun_prop) (by fun_prop)] at e2
      have e3 : q * 1 = v := by
        rw [mul_one, hq]; exact NNReal.coe_injective hs
      rw [e3, mul_zero, zero_add] at e2
      exact e2.symm
    have hval : ∀ s : ℝ, s ^ 2 = v → ∫ x, |x| ∂(gaussianReal m v) =
        ∫ x, |s * x + m| ∂(gaussianReal 0 1) := fun s hs => by
      rw [hmap s hs, integral_map (by fun_prop) (by fun_prop)]
    have hsq : √(v : ℝ) ^ 2 = v := Real.sq_sqrt v.2
    have a := hval (√(v : ℝ)) hsq
    have b := hval (-√(v : ℝ)) (by rw [neg_sq, hsq])
    have hi : ∀ s : ℝ, Integrable (fun x => |s * x + m|) (gaussianReal 0 1) := fun s =>
      (((integrable_abs_gaussianReal 0 1).const_mul s).add (integrable_const m)).abs
    have h3 : ∫ x, 2 * √(v : ℝ) * |x| ∂(gaussianReal 0 1) ≤
        ∫ x, (|√(v : ℝ) * x + m| + |-√(v : ℝ) * x + m|) ∂(gaussianReal 0 1) := by
      refine integral_mono ((integrable_abs_gaussianReal 0 1).abs.const_mul _)
        ((hi _).add (hi _)) fun x => ?_
      have h4 := abs_sub (√(v : ℝ) * x + m) (-√(v : ℝ) * x + m)
      have h5 : √(v : ℝ) * x + m - (-√(v : ℝ) * x + m) = 2 * √(v : ℝ) * x := by ring
      rw [h5, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √(v : ℝ))] at h4
      exact h4
    rw [integral_const_mul, integral_add (hi _) (hi _), ← a, ← b, integral_abs_gaussian] at h3
    linarith
  have h3 : √(∫ x, x ^ 2 ∂(gaussianReal m v)) ≤ |m| + √(v : ℝ) := by
    rw [integral_sq_gaussianReal]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hq : √(v : ℝ) ^ 2 = (v : ℝ) := Real.sq_sqrt v.coe_nonneg
    nlinarith [sq_abs m, mul_nonneg (abs_nonneg m) hσ]
  have h4 : √(v : ℝ) ≤ (√(2 / π))⁻¹ * ∫ x, |x| ∂(gaussianReal m v) := by
    rw [inv_mul_eq_div, le_div_iff₀ hκ]; exact h2
  linarith

/-- Bessel's inequality for two orthonormal vectors. -/
theorem bessel_two {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {e₁ e₂ : V}
    (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (d : V) :
    ⟪e₁, d⟫ ^ 2 + ⟪e₂, d⟫ ^ 2 ≤ ‖d‖ ^ 2 := by
  obtain ⟨α, hα⟩ : ∃ α, α = ⟪e₁, d⟫ := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β, β = ⟪e₂, d⟫ := ⟨_, rfl⟩
  have k1 := norm_sub_sq_real d (α • e₁ + β • e₂)
  have k2 := norm_add_sq_real (α • e₁) (β • e₂)
  have k3 : ⟪d, α • e₁ + β • e₂⟫ = α ^ 2 + β ^ 2 := by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, real_inner_comm e₁ d,
      real_inner_comm e₂ d, ← hα, ← hβ]
    ring
  have k4 : ⟪α • e₁, β • e₂⟫ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, h12, mul_zero, mul_zero]
  have k5 : ‖α • e₁‖ ^ 2 = α ^ 2 := by rw [norm_smul, h1, mul_one, norm_eq_abs, sq_abs]
  have k6 : ‖β • e₂‖ ^ 2 = β ^ 2 := by rw [norm_smul, h2, mul_one, norm_eq_abs, sq_abs]
  rw [k4, k5, k6] at k2
  rw [k3, k2] at k1
  rw [← hα, ← hβ]
  have := sq_nonneg ‖d - (α • e₁ + β • e₂)‖
  linarith

section Mean
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem integrable_inner {μ : Measure V} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x => ‖x‖ ^ 2) μ) (e : V) : Integrable (fun x => ⟪e, x⟫) μ := by
  refine ((integrable_inner_mul hsq e e).add (integrable_const 1)).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  simp only [Pi.add_apply, norm_eq_abs]
  nlinarith [sq_nonneg (|⟪e, x⟫| - 1), sq_abs ⟪e, x⟫, abs_nonneg ⟪e, x⟫]

/-- `E|⟨e, G⟩| = ‖e‖ √(2/π)`. -/
theorem integral_abs_inner (e : V) :
    ∫ x, |⟪e, x⟫| ∂(stdGaussian V) = ‖e‖ * √(2 / π) := by
  have h1 : ∫ x, |⟪e, x⟫| ∂(stdGaussian V) = ∫ y, |y| ∂(gaussianReal 0 (‖e‖ ^ 2).toNNReal) := by
    rw [← stdGaussian_map_inner, integral_map (by fun_prop) (by fun_prop)]
  have h2 : gaussianReal 0 (‖e‖ ^ 2).toNNReal = (gaussianReal 0 1).map (fun x => ‖e‖ * x) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp
  rw [h1, h2, integral_map (by fun_prop) (by fun_prop)]
  simp_rw [abs_mul, abs_norm]
  rw [integral_const_mul, integral_abs_gaussian]

theorem sqrt_two_div_pi_le_one : √(2 / π) ≤ 1 := by
  have h : 2 / π ≤ 1 := by rw [div_le_one pi_pos]; exact two_le_pi
  exact (Real.sqrt_le_sqrt h).trans_eq Real.sqrt_one

/-- The first absolute moments of the mixture vanish as `ε ↓ 0`. -/
theorem integral_abs_inner_twoScale_le {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {e : V}
    (he : ‖e‖ = 1) : ∫ x, |⟪e, x⟫| ∂(twoScale V ε) ≤ ε + √ε := by
  have hb := broadScale_pos h0 h1
  have hz : ∀ ρ : ℝ, 0 < ρ → Integrable (fun x => |⟪e, x⟫|) (scaleGauss V ρ) ∧
      ∫ x, |⟪e, x⟫| ∂(scaleGauss V ρ) ≤ ρ := fun ρ hρ => by
    refine ⟨(integrable_inner (isAdm_scaleGauss hρ).sq e).abs, ?_⟩
    unfold scaleGauss
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [real_inner_smul_right, abs_mul, abs_of_pos hρ]
    rw [integral_const_mul, integral_abs_inner, he, one_mul]
    exact mul_le_of_le_one_right hρ.le sqrt_two_div_pi_le_one
  rw [(integrable_twoScale h0 h1 (hz ε h0).1 (hz _ hb).1).2]
  have a := mul_le_mul_of_nonneg_left (hz ε h0).2 (show 0 ≤ 1 - ε by linarith)
  have b := mul_le_mul_of_nonneg_left (hz _ hb).2 h0.le
  linarith [twoScale_mean_lt h0 h1]

/-- `E min(⟨e₁, G⟩², ⟨e₂, G⟩²) = 1 - 2/π` for orthonormal `e₁, e₂`. -/
theorem integral_min_sq {e₁ e₂ : V} (h1 : ‖e₁‖ = 1) (h2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    ∫ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 ∂(stdGaussian V) = 1 - 2 / π := by
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h1, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, h2, one_pow]
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm]; exact h12
  have hp : ‖e₁ + e₂‖ = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _),
      ← real_inner_self_eq_norm_mul_norm, inner_add_left, inner_add_right, inner_add_right,
      h11, h12, h21, h22]; norm_num
  have hq : ‖e₁ - e₂‖ = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _),
      ← real_inner_self_eq_norm_mul_norm, inner_sub_left, inner_sub_right, inner_sub_right,
      h11, h12, h21, h22]; norm_num
  have hadj : ∀ (e : V) (t : ℝ), ContinuousLinearMap.adjoint (innerSL ℝ e : V →L[ℝ] ℝ) t = t • e := by
    intro e t
    refine ext_inner_right ℝ fun y => ?_
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_smul_left]
    simp [mul_comm]
  have hind : IndepFun (fun x => ⟪e₁ + e₂, x⟫) (fun x => ⟪e₁ - e₂, x⟫) (stdGaussian V) := by
    refine gaussian_indep (innerSL ℝ (e₁ + e₂) : V →L[ℝ] ℝ) (innerSL ℝ (e₁ - e₂) : V →L[ℝ] ℝ)
      fun x y => ?_
    rw [hadj, hadj, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_sub_right,
      inner_sub_right, h11, h12, h21, h22]
    ring
  have hprod : ∫ x, |⟪e₁ + e₂, x⟫| * |⟪e₁ - e₂, x⟫| ∂(stdGaussian V) = 2 * (2 / π) := by
    have h3 := (hind.comp (φ := fun y => |y|) (ψ := fun y => |y|) (by fun_prop)
      (by fun_prop)).integral_fun_mul_eq_mul_integral (by fun_prop) (by fun_prop)
    simp only [Function.comp_apply] at h3
    rw [h3, integral_abs_inner, integral_abs_inner, hp, hq]
    have h4 : √(2 / π) * √(2 / π) = 2 / π := Real.mul_self_sqrt (by positivity)
    have h5 : √2 * √2 = (2 : ℝ) := Real.mul_self_sqrt (by norm_num)
    calc √2 * √(2 / π) * (√2 * √(2 / π)) = (√2 * √2) * (√(2 / π) * √(2 / π)) := by ring
      _ = _ := by rw [h4, h5]
  have hpt : ∀ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 =
      (⟪e₁, x⟫ * ⟪e₁, x⟫ + ⟪e₂, x⟫ * ⟪e₂, x⟫ - |⟪e₁ + e₂, x⟫| * |⟪e₁ - e₂, x⟫|) / 2 := fun x => by
    rw [← abs_mul, inner_add_left, inner_sub_left,
      show (⟪e₁, x⟫ + ⟪e₂, x⟫) * (⟪e₁, x⟫ - ⟪e₂, x⟫) = |⟪e₁, x⟫| ^ 2 - |⟪e₂, x⟫| ^ 2 by
        rw [sq_abs, sq_abs]; ring,
      show ⟪e₁, x⟫ * ⟪e₁, x⟫ = |⟪e₁, x⟫| ^ 2 by rw [sq_abs]; ring,
      show ⟪e₂, x⟫ * ⟪e₂, x⟫ = |⟪e₂, x⟫| ^ 2 by rw [sq_abs]; ring]
    rcases le_total |⟪e₁, x⟫| |⟪e₂, x⟫| with h | h
    · have h6 : |⟪e₁, x⟫| ^ 2 ≤ |⟪e₂, x⟫| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [min_eq_left h, abs_of_nonpos (a := |⟪e₁, x⟫| ^ 2 - |⟪e₂, x⟫| ^ 2) (by linarith)]; ring
    · have h6 : |⟪e₂, x⟫| ^ 2 ≤ |⟪e₁, x⟫| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [min_eq_right h, abs_of_nonneg (a := |⟪e₁, x⟫| ^ 2 - |⟪e₂, x⟫| ^ 2) (by linarith)]; ring
  have hsq := (isAdm_stdGaussian (V := V)).sq
  have i1 := integrable_inner_mul hsq e₁ e₁
  have i2 := integrable_inner_mul hsq e₂ e₂
  have i3 : Integrable (fun x => |⟪e₁ + e₂, x⟫| * |⟪e₁ - e₂, x⟫|) (stdGaussian V) := by
    have := (integrable_inner_mul hsq (e₁ + e₂) (e₁ - e₂)).abs
    simpa only [abs_mul] using this
  simp_rw [hpt]
  have a1 : ∫ x, (⟪e₁, x⟫ * ⟪e₁, x⟫ + ⟪e₂, x⟫ * ⟪e₂, x⟫) ∂(stdGaussian V) =
      ∫ x, ⟪e₁, x⟫ * ⟪e₁, x⟫ ∂(stdGaussian V) + ∫ x, ⟪e₂, x⟫ * ⟪e₂, x⟫ ∂(stdGaussian V) :=
    integral_add i1 i2
  have a2 : ∫ x, (⟪e₁, x⟫ * ⟪e₁, x⟫ + ⟪e₂, x⟫ * ⟪e₂, x⟫ -
        |⟪e₁ + e₂, x⟫| * |⟪e₁ - e₂, x⟫|) ∂(stdGaussian V) =
      ∫ x, (⟪e₁, x⟫ * ⟪e₁, x⟫ + ⟪e₂, x⟫ * ⟪e₂, x⟫) ∂(stdGaussian V) -
        ∫ x, |⟪e₁ + e₂, x⟫| * |⟪e₁ - e₂, x⟫| ∂(stdGaussian V) :=
    integral_sub (i1.add i2) i3
  rw [integral_div, a2, a1,
    integral_inner_mul_stdGaussian, integral_inner_mul_stdGaussian, hprod, h11, h22]
  ring

theorem integrable_min_sq {μ : Measure V} (hsq : Integrable (fun x => ‖x‖ ^ 2) μ) (e₁ e₂ : V) :
    Integrable (fun x => (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2) μ := by
  refine (integrable_inner_mul hsq e₁ e₁).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  rw [norm_of_nonneg (sq_nonneg _), show ⟪e₁, x⟫ * ⟪e₁, x⟫ = |⟪e₁, x⟫| ^ 2 by rw [sq_abs]; ring]
  exact pow_le_pow_left₀ (le_min (abs_nonneg _) (abs_nonneg _)) (min_le_left _ _) 2

theorem integral_min_sq_twoScale {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {e₁ e₂ : V}
    (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) :
    ∫ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 ∂(twoScale V ε) = 1 - 2 / π := by
  have hb := broadScale_pos h0 h1
  have hz : ∀ ρ : ℝ, 0 < ρ → ∫ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 ∂(scaleGauss V ρ) =
      ρ ^ 2 * (1 - 2 / π) := fun ρ hρ => by
    unfold scaleGauss
    rw [integral_map (by fun_prop) (by fun_prop), ← integral_min_sq he1 he2 h12,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [real_inner_smul_right, abs_mul, abs_of_pos hρ]
    rw [← mul_min_of_nonneg _ _ hρ.le, mul_pow]
  rw [(integrable_twoScale h0 h1 (integrable_min_sq (isAdm_scaleGauss h0).sq _ _)
    (integrable_min_sq (isAdm_scaleGauss hb).sq _ _)).2, hz ε h0, hz _ hb]
  linear_combination (1 - 2 / π) * twoScale_variance h0 h1

/-! ### Lower bounds for couplings -/

/-- A coupling lower bound against laws with a real Gaussian marginal. -/
theorem w2_lower_gaussian {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) {e : V} (he : ‖e‖ = 1)
    {ν : Measure V} {m : ℝ} {v : NNReal} (hν : ν.map (fun x => ⟪e, x⟫) = gaussianReal m v)
    {κ : Measure (V × V)} (hκ : κ ∈ couplings (twoScale V ε) ν) :
    1 ≤ ENNReal.ofReal (1 + (√(2 / π))⁻¹) * ENNReal.ofReal (ε + √ε) +
      (ENNReal.ofReal (1 + (√(2 / π))⁻¹) + 1) * eLpNorm (fun z : V × V => z.1 - z.2) 2 κ := by
  have := twoScale_prob (V := V) h0 h1
  have hp : IsProbabilityMeasure κ := by
    constructor
    rw [← Measure.fst_univ, hκ.1, measure_univ]
  set L := ENNReal.ofReal (1 + (√(2 / π))⁻¹)
  set w := eLpNorm (fun z : V × V => z.1 - z.2) 2 κ
  let Y : V × V → ℝ := fun z => ⟪e, z.1⟫
  let Z : V × V → ℝ := fun z => ⟪e, z.2⟫
  have hY : Measurable Y := by fun_prop
  have hZ : Measurable Z := by fun_prop
  have mY : κ.map Y = (twoScale V ε).map (fun x => ⟪e, x⟫) := by
    rw [← hκ.1, Measure.fst, Measure.map_map (by fun_prop) measurable_fst]; rfl
  have mZ : κ.map Z = gaussianReal m v := by
    rw [← hν, ← hκ.2, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]; rfl
  have nmap : ∀ (p : ℝ≥0∞) {f : V × V → ℝ} (_ : Measurable f),
      eLpNorm f p κ = eLpNorm (fun x : ℝ => x) p (κ.map f) := fun p f hf => by
    rw [eLpNorm_map_measure (by fun_prop) hf.aemeasurable]; rfl
  have a1 : eLpNorm Y 2 κ = 1 := by
    have h2 : Integrable (fun x => ⟪e, x⟫ ^ 2) (twoScale V ε) := by
      simpa [sq] using integrable_inner_mul (isAdm_twoScale (V := V) h0 h1).sq e e
    have h3 : ∫ x, ⟪e, x⟫ ^ 2 ∂(twoScale V ε) = 1 := by
      have := integral_twoScale_inner (V := V) h0 h1 e e
      rw [real_inner_self_eq_norm_sq, he, one_pow] at this
      simpa [sq] using this
    rw [nmap 2 hY, mY, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    change eLpNorm (fun x => ⟪e, x⟫) 2 _ = 1
    rw [eLpNorm_two_ofReal (by fun_prop) h2, h3]
    simp
  have a2 : eLpNorm Y 1 κ ≤ ENNReal.ofReal (ε + √ε) := by
    rw [nmap 1 hY, mY, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
    change eLpNorm (fun x => ⟪e, x⟫) 1 _ ≤ _
    rw [eLpNorm_one_ofReal (integrable_inner (isAdm_twoScale h0 h1).sq e)]
    exact ENNReal.ofReal_le_ofReal (integral_abs_inner_twoScale_le h0 h1 he)
  have a3 : eLpNorm Z 2 κ ≤ L * eLpNorm Z 1 κ := by
    rw [nmap 2 hZ, nmap 1 hZ, mZ, eLpNorm_two_ofReal (by fun_prop) (integrable_sq_gaussianReal m v),
      eLpNorm_one_ofReal (integrable_abs_gaussianReal m v), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (gaussian_rms_le m v)
  have a4 : eLpNorm (Y - Z) 2 κ ≤ w := by
    refine eLpNorm_mono_ae (hY.sub hZ).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    change ‖⟪e, z.1⟫ - ⟪e, z.2⟫‖ ≤ ‖z.1 - z.2‖
    rw [← inner_sub_right]
    simpa [he] using norm_inner_le_norm (𝕜 := ℝ) e (z.1 - z.2)
  have a5 : eLpNorm (Y - Z) 1 κ ≤ w := (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num)).trans a4
  have b1 : eLpNorm Y 2 κ ≤ eLpNorm Z 2 κ + eLpNorm (Y - Z) 2 κ := by
    have := eLpNorm_add_le (μ := κ) (p := 2) (f := Z) (g := Y - Z) (by norm_num)
    rwa [add_sub_cancel] at this
  have b2 : eLpNorm Z 1 κ ≤ eLpNorm Y 1 κ + eLpNorm (Y - Z) 1 κ := by
    have := eLpNorm_sub_le (μ := κ) (p := 1) (f := Y) (g := Y - Z) le_rfl
    rwa [sub_sub_cancel] at this
  calc 1 = eLpNorm Y 2 κ := a1.symm
    _ ≤ eLpNorm Z 2 κ + eLpNorm (Y - Z) 2 κ := b1
    _ ≤ L * (ENNReal.ofReal (ε + √ε) + w) + w := by
        gcongr
        exact a3.trans (by gcongr; exact b2.trans (add_le_add a2 a5))
    _ = _ := by ring

/-- A coupling lower bound against laws for which two orthonormal functionals are independent. -/
theorem w2_lower_indep {μ ν : Measure V} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x => ‖x‖ ^ 2) μ) {e₁ e₂ : V} (he1 : ‖e₁‖ = 1) (he2 : ‖e₂‖ = 1)
    (h12 : ⟪e₁, e₂⟫ = 0) (hν : IndepFun (fun x => ⟪e₁, x⟫) (fun x => ⟪e₂, x⟫) ν)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : ∫ x, |⟪e₁, x⟫| ∂μ ≤ s) (hs2 : ∫ x, |⟪e₂, x⟫| ∂μ ≤ s)
    {κ : Measure (V × V)} (hκ : κ ∈ couplings μ ν) :
    ENNReal.ofReal √(∫ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 ∂μ) ≤
      ENNReal.ofReal s + 2 * eLpNorm (fun z : V × V => z.1 - z.2) 2 κ := by
  have hp : IsProbabilityMeasure κ := by
    constructor
    rw [← Measure.fst_univ, hκ.1, measure_univ]
  set w := eLpNorm (fun z : V × V => z.1 - z.2) 2 κ with hw
  let a : V × V → ℝ := fun z => ⟪e₁, z.1⟫
  let b : V × V → ℝ := fun z => ⟪e₂, z.1⟫
  let a' : V × V → ℝ := fun z => ⟪e₁, z.2⟫
  let b' : V × V → ℝ := fun z => ⟪e₂, z.2⟫
  have ma : Measurable a := by fun_prop
  have mb : Measurable b := by fun_prop
  have ma' : Measurable a' := by fun_prop
  have mb' : Measurable b' := by fun_prop
  let f : ℝ × ℝ → ℝ := fun p => min |p.1| |p.2|
  have mf : Measurable f := by fun_prop
  have hf : ∀ x y x' y' : ℝ, |f (x, y) - f (x', y')| ≤ max |x - x'| |y - y'| := by
    intro x y x' y'
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le_max ?_ ?_) <;> exact abs_abs_sub_abs_le _ _
  have hb1 : ∀ d : V, |⟪e₁, d⟫| ≤ ‖d‖ := fun d => by
    simpa [he1] using abs_real_inner_le_norm e₁ d
  have hb2 : ∀ d : V, |⟪e₂, d⟫| ≤ ‖d‖ := fun d => by
    simpa [he2] using abs_real_inner_le_norm e₂ d
  -- step 1
  have B1 : eLpNorm (fun z => f (a z, b z)) 2 κ ≤ eLpNorm (fun z => f (a' z, b' z)) 2 κ + w := by
    have h := eLpNorm_add_le (μ := κ) (p := 2) (f := fun z => f (a' z, b' z))
      (g := fun z => f (a z, b z) - f (a' z, b' z)) (by norm_num)
    have h2 : ((fun z => f (a' z, b' z)) + fun z => f (a z, b z) - f (a' z, b' z)) =
        fun z => f (a z, b z) := by ext z; simp
    rw [h2] at h
    refine h.trans (add_le_add le_rfl ?_)
    refine eLpNorm_mono_ae ((mf.comp (ma.prodMk mb)).sub
      (mf.comp (ma'.prodMk mb'))).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    refine (hf _ _ _ _).trans (max_le ?_ ?_)
    · change |⟪e₁, z.1⟫ - ⟪e₁, z.2⟫| ≤ _; rw [← inner_sub_right]; exact hb1 _
    · change |⟪e₂, z.1⟫ - ⟪e₂, z.2⟫| ≤ _; rw [← inner_sub_right]; exact hb2 _
  -- step 2: independence under `ν`
  have hind : κ.map (fun z => (a' z, b' z)) = (κ.map a').prod (κ.map b') := by
    have h1 : κ.map (fun z => (a' z, b' z)) = ν.map (fun x => (⟪e₁, x⟫, ⟪e₂, x⟫)) := by
      rw [← hκ.2, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]; rfl
    have h2 : κ.map a' = ν.map (fun x => ⟪e₁, x⟫) := by
      rw [← hκ.2, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]; rfl
    have h3 : κ.map b' = ν.map (fun x => ⟪e₂, x⟫) := by
      rw [← hκ.2, Measure.snd, Measure.map_map (by fun_prop) measurable_snd]; rfl
    have : IsProbabilityMeasure ν := by
      constructor; rw [← hκ.2, Measure.snd_univ, measure_univ]
    rw [h1, h2, h3]
    exact (indepFun_iff_map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)).mp hν
  have B2 : eLpNorm (fun z => f (a' z, b' z)) 2 κ =
      eLpNorm (fun p : (V × V) × (V × V) => f (a' p.1, b' p.2)) 2 (κ.prod κ) := by
    have h1 : eLpNorm (fun z => f (a' z, b' z)) 2 κ = eLpNorm f 2 (κ.map fun z => (a' z, b' z)) := by
      rw [eLpNorm_map_measure mf.aestronglyMeasurable (ma'.prodMk mb').aemeasurable]; rfl
    rw [h1, hind, Measure.map_prod_map _ _ ma' mb',
      eLpNorm_map_measure mf.aestronglyMeasurable (ma'.prodMap mb').aemeasurable]
    rfl
  -- step 3
  let g : (V × V) × (V × V) → ℝ := fun p => √((a p.1 - a' p.1) ^ 2 + (b p.2 - b' p.2) ^ 2)
  have mg : Measurable g :=
    ((((ma.sub ma').comp measurable_fst).pow_const 2).add
      (((mb.sub mb').comp measurable_snd).pow_const 2)).sqrt
  have B3 : eLpNorm (fun p : (V × V) × (V × V) => f (a' p.1, b' p.2)) 2 (κ.prod κ) ≤
      eLpNorm (fun p : (V × V) × (V × V) => f (a p.1, b p.2)) 2 (κ.prod κ) +
        eLpNorm g 2 (κ.prod κ) := by
    have m1 : Measurable (fun p : (V × V) × (V × V) => f (a p.1, b p.2)) :=
      mf.comp ((ma.comp measurable_fst).prodMk (mb.comp measurable_snd))
    have m2 : Measurable (fun p : (V × V) × (V × V) => f (a' p.1, b' p.2)) :=
      mf.comp ((ma'.comp measurable_fst).prodMk (mb'.comp measurable_snd))
    have h := eLpNorm_add_le (μ := κ.prod κ) (p := 2) (f := fun p => f (a p.1, b p.2))
      (g := fun p => f (a' p.1, b' p.2) - f (a p.1, b p.2)) (by norm_num)
    have h2 : ((fun p : (V × V) × (V × V) => f (a p.1, b p.2)) +
        fun p => f (a' p.1, b' p.2) - f (a p.1, b p.2)) = fun p => f (a' p.1, b' p.2) := by
      ext z; simp
    rw [h2] at h
    refine h.trans (add_le_add le_rfl ?_)
    refine eLpNorm_mono_ae (m2.sub m1).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_eq_abs, abs_sub_comm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (hf _ _ _ _).trans (max_le ?_ ?_)
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (b p.2 - b' p.2)])
    · exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (a p.1 - a' p.1)])
  have esq : ∀ y : ℝ, ‖y‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (y ^ 2) := fun y => by
    rw [enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), rpow_two,
      sq_abs]
  have B4 : eLpNorm g 2 (κ.prod κ) ≤ w := by
    rw [hw, eLpNorm_two_eq mg.aestronglyMeasurable, eLpNorm_two_eq (by fun_prop)]
    gcongr ?_ ^ _
    have h1 : ∀ p, ‖g p‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((a p.1 - a' p.1) ^ 2) +
        ENNReal.ofReal ((b p.2 - b' p.2) ^ 2) := fun p => by
      rw [esq, Real.sq_sqrt (by positivity), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    have m1 : Measurable fun z => ENNReal.ofReal ((a z - a' z) ^ 2) :=
      ((ma.sub ma').pow_const 2).ennreal_ofReal
    have m2 : Measurable fun z => ENNReal.ofReal ((b z - b' z) ^ 2) :=
      ((mb.sub mb').pow_const 2).ennreal_ofReal
    have m1' : Measurable fun p : (V × V) × (V × V) => ENNReal.ofReal ((a p.1 - a' p.1) ^ 2) :=
      m1.comp measurable_fst
    simp_rw [h1]
    rw [lintegral_add_left m1']
    have h2 : ∫⁻ p, ENNReal.ofReal ((a p.1 - a' p.1) ^ 2) ∂(κ.prod κ) =
        ∫⁻ z, ENNReal.ofReal ((a z - a' z) ^ 2) ∂κ := by
      exact (lintegral_map m1 measurable_fst).symm.trans (by rw [← Measure.fst, Measure.fst_prod])
    have h3 : ∫⁻ p, ENNReal.ofReal ((b p.2 - b' p.2) ^ 2) ∂(κ.prod κ) =
        ∫⁻ z, ENNReal.ofReal ((b z - b' z) ^ 2) ∂κ := by
      exact (lintegral_map m2 measurable_snd).symm.trans (by rw [← Measure.snd, Measure.snd_prod])
    rw [h2, h3, ← lintegral_add_left m1]
    refine lintegral_mono fun z => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ofReal_norm_eq_enorm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), rpow_two]
    apply ENNReal.ofReal_le_ofReal
    change (⟪e₁, z.1⟫ - ⟪e₁, z.2⟫) ^ 2 + (⟪e₂, z.1⟫ - ⟪e₂, z.2⟫) ^ 2 ≤ _
    rw [← inner_sub_right, ← inner_sub_right]
    set d := z.1 - z.2
    exact bessel_two he1 he2 h12 d
  -- step 4
  have mom : ∀ e : V, ∫ x, |⟪e, x⟫| ∂μ ≤ s → ∫⁻ z : V × V, ENNReal.ofReal |⟪e, z.1⟫| ∂κ ≤
      ENNReal.ofReal s := fun e hes => by
    have h1 : ∫⁻ z : V × V, ENNReal.ofReal |⟪e, z.1⟫| ∂κ = ∫⁻ x, ENNReal.ofReal |⟪e, x⟫| ∂μ := by
      rw [← hκ.1, Measure.fst, lintegral_map (by fun_prop) measurable_fst]
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal (integrable_inner hsq e).abs
      (ae_of_all _ fun x => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hes
  have B5 : eLpNorm (fun p : (V × V) × (V × V) => f (a p.1, b p.2)) 2 (κ.prod κ) ≤
      ENNReal.ofReal s := by
    have m1 : Measurable (fun p : (V × V) × (V × V) => f (a p.1, b p.2)) :=
      mf.comp ((ma.comp measurable_fst).prodMk (mb.comp measurable_snd))
    rw [eLpNorm_two_eq m1.aestronglyMeasurable]
    have h1 : ∫⁻ p, ‖f (a p.1, b p.2)‖ₑ ^ (2 : ℝ) ∂(κ.prod κ) ≤
        ENNReal.ofReal s * ENNReal.ofReal s := by
      calc _ ≤ ∫⁻ p, ENNReal.ofReal |a p.1| * ENNReal.ofReal |b p.2| ∂(κ.prod κ) := by
            refine lintegral_mono fun p => ?_
            rw [esq, ← ENNReal.ofReal_mul (abs_nonneg _)]
            apply ENNReal.ofReal_le_ofReal
            change (min |a p.1| |b p.2|) ^ 2 ≤ _
            rw [sq]
            exact mul_le_mul (min_le_left _ _) (min_le_right _ _)
              (le_min (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)
        _ = (∫⁻ z, ENNReal.ofReal |a z| ∂κ) * ∫⁻ z, ENNReal.ofReal |b z| ∂κ :=
            lintegral_prod_mul (continuous_abs.measurable.comp ma).ennreal_ofReal.aemeasurable
              (continuous_abs.measurable.comp mb).ennreal_ofReal.aemeasurable
        _ ≤ _ := mul_le_mul' (mom e₁ hs1) (mom e₂ hs2)
    calc _ ≤ (ENNReal.ofReal s * ENNReal.ofReal s) ^ (1 / 2 : ℝ) := by gcongr
      _ = ENNReal.ofReal s := by
          rw [← ENNReal.ofReal_mul hs, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
            ← Real.sqrt_eq_rpow, Real.sqrt_mul_self hs]
  have B6 : ENNReal.ofReal √(∫ x, (min |⟪e₁, x⟫| |⟪e₂, x⟫|) ^ 2 ∂μ) =
      eLpNorm (fun z => f (a z, b z)) 2 κ := by
    have m0 : Measurable (fun x : V => min |⟪e₁, x⟫| |⟪e₂, x⟫|) := by fun_prop
    rw [← eLpNorm_two_ofReal m0.aestronglyMeasurable (integrable_min_sq hsq e₁ e₂), ← hκ.1,
      Measure.fst, eLpNorm_map_measure m0.aestronglyMeasurable measurable_fst.aemeasurable]
    rfl
  rw [B6]
  calc _ ≤ eLpNorm (fun z => f (a' z, b' z)) 2 κ + w := B1
    _ ≤ (ENNReal.ofReal s + w) + w := by
        gcongr
        rw [B2]
        exact B3.trans (add_le_add B5 B4)
    _ = _ := by ring

end Mean

/-! ### The theorem -/

theorem tendsto_scaleSum : Tendsto (fun ε : ℝ => ε + √ε) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have h : ContinuousAt (fun ε : ℝ => ε + √ε) 0 := by fun_prop
  have h2 : Tendsto (fun ε : ℝ => ε + √ε) (𝓝 0) (𝓝 0) := by simpa [ContinuousAt] using h
  exact h2.mono_left nhdsWithin_le_nhds

namespace Datum
variable {ι : Type*} [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

theorem eventually_small : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
  Ioo_mem_nhdsGT (by norm_num)

/-- **Theorem 3(a).** If `U ≠ 0`, the `W₂` distance of `X_ε` to the extremizer set stays bounded
away from zero. -/
theorem IsGeom.w2E_twoScale_noncommuting (hV : ValdimarssonCharacterization ι V H)
    (hG : D.IsGeom) (hU : D.dep ≠ ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ENNReal.ofReal c ≤ D.w2E (twoScale V ε) := by
  obtain ⟨e, he, hn⟩ := exists_unit_mem hU
  set l : ℝ := 1 + (√(2 / π))⁻¹ with hl
  have hl0 : 0 < l := by positivity
  refine ⟨1 / (2 * (l + 1)), by positivity, ?_⟩
  have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε + √ε < 1 / (2 * l) :=
    tendsto_scaleSum.eventually (gt_mem_nhds (by positivity))
  filter_upwards [eventually_small, h1] with ε hε hs
  refine le_iInf₂ fun ν hν => le_iInf₂ fun κ hκ => ?_
  obtain ⟨m, v, _, hν'⟩ := hG.extremizer_marginal_gaussian hV he (ne_zero_of_norm_one hn) hν
  have h2 := w2_lower_gaussian hε.1 hε.2 hn hν' hκ
  set w := eLpNorm (fun z : V × V => z.1 - z.2) 2 κ
  by_cases hw : w = ∞
  · rw [hw]; exact le_top
  rw [← ENNReal.ofReal_toReal hw] at h2 ⊢
  apply ENNReal.ofReal_le_ofReal
  rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hl0.le, ← ENNReal.ofReal_add hl0.le zero_le_one,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add
      (mul_nonneg hl0.le (add_nonneg hε.1.le (Real.sqrt_nonneg _)))
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg),
    ENNReal.ofReal_le_ofReal_iff (add_nonneg
      (mul_nonneg hl0.le (add_nonneg hε.1.le (Real.sqrt_nonneg _)))
      (mul_nonneg (by positivity) ENNReal.toReal_nonneg))] at h2
  have h3 : l * (ε + √ε) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hs.le hl0.le
    rwa [show l * (1 / (2 * l)) = 1 / 2 by field_simp] at this
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Two orthonormal functionals from different blocks are independent under every admissible
extremizer of a commuting datum. -/
theorem IsGeom.exists_indep_pair (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) :
    ∃ e₁ e₂ : V, ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫ = 0 ∧ ∀ ν ∈ D.extremizers,
      IndepFun (fun x => ⟪e₁, x⟫) (fun x => ⟪e₂, x⟫) ν := by
  let i₁ : Fin D.r := ⟨0, by omega⟩
  let i₂ : Fin D.r := ⟨1, by omega⟩
  have hne : i₁ ≠ i₂ := by simp [i₁, i₂]
  obtain ⟨e₁, h1, hn1⟩ := exists_unit_mem (Vb_ne_bot i₁)
  obtain ⟨e₂, h2, hn2⟩ := exists_unit_mem (Vb_ne_bot i₂)
  refine ⟨e₁, e₂, hn1, hn2, Submodule.isOrtho_iff_inner_eq.mp (Vb_ortho hne) _ h1 _ h2, ?_⟩
  intro ν hν
  have := hν.1.prob
  have hp : ∀ i, IsProbabilityMeasure (ν.map (D.Vb i).orthogonalProjectionOnto) := fun i =>
    isProb_map ν (D.Vb i).orthogonalProjectionOnto.measurable
  have hi : iIndepFun (fun i => ((D.Vb i).orthogonalProjectionOnto : V → D.Vb i)) ν := by
    rw [hG.eq_margProd hU hr hν]
    exact iIndep_compProd _ _
  have h3 := (hi.indepFun hne).comp (φ := fun y : D.Vb i₁ => ⟪(⟨e₁, h1⟩ : D.Vb i₁), y⟫)
    (ψ := fun y : D.Vb i₂ => ⟪(⟨e₂, h2⟩ : D.Vb i₂), y⟫) (by fun_prop) (by fun_prop)
  have key : ∀ {K : Submodule ℝ V} {e : V} (he : e ∈ K), (fun y : K => ⟪(⟨e, he⟩ : K), y⟫) ∘
      K.orthogonalProjectionOnto = fun x => ⟪e, x⟫ := fun {K e} he => by
    ext x
    change ⟪e, K.starProjection x⟫ = ⟪e, x⟫
    rw [← K.inner_starProjection_left_eq_right, starProj_of_mem he]
  rwa [key h1, key h2] at h3

/-- Quantitative form of Theorem 3(b). -/
theorem IsGeom.w2E_twoScale_commuting_ge (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r)
    {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    ENNReal.ofReal ((√(1 - 2 / π) - (ε + √ε)) / 2) ≤ D.w2E (twoScale V ε) := by
  obtain ⟨e₁, e₂, hn1, hn2, h12, hind⟩ := hG.exists_indep_pair hU hr
  have := twoScale_prob (V := V) h0 h1
  refine le_iInf₂ fun ν hν => le_iInf₂ fun κ hκ => ?_
  have hs : 0 ≤ ε + √ε := add_nonneg h0.le (Real.sqrt_nonneg _)
  have h2 := w2_lower_indep (isAdm_twoScale h0 h1).sq hn1 hn2 h12 (hind ν hν) hs
    (integral_abs_inner_twoScale_le h0 h1 hn1) (integral_abs_inner_twoScale_le h0 h1 hn2) hκ
  rw [integral_min_sq_twoScale h0 h1 hn1 hn2 h12] at h2
  set w := eLpNorm (fun z : V × V => z.1 - z.2) 2 κ
  by_cases hw : w = ∞
  · rw [hw]; exact le_top
  rw [← ENNReal.ofReal_toReal hw] at h2 ⊢
  apply ENNReal.ofReal_le_ofReal
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add hs (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
  linarith

/-- **Theorem 3(b).** If `U = 0` and `r ≥ 2`,
`liminf W₂(X_ε, E) ≥ ½ √(1 - 2/π) > 0.301`. -/
theorem IsGeom.liminf_w2E_commuting (hG : D.IsGeom) (hU : D.dep = ⊥) (hr : 2 ≤ D.r) :
    ENNReal.ofReal (√(1 - 2 / π) / 2) ≤
      liminf (fun ε => D.w2E (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) := by
  have h1 : Tendsto (fun ε : ℝ => ENNReal.ofReal ((√(1 - 2 / π) - (ε + √ε)) / 2))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (ENNReal.ofReal (√(1 - 2 / π) / 2))) := by
    have h2 := ((tendsto_const_nhds (x := √(1 - 2 / π))).sub tendsto_scaleSum).div_const 2
    rw [sub_zero] at h2
    exact ENNReal.tendsto_ofReal h2
  rw [← h1.liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_small] with ε hε using hG.w2E_twoScale_commuting_ge hU hr hε.1 hε.2

/-- **Theorem 3(a), liminf form.** -/
theorem IsGeom.liminf_w2E_noncommuting (hV : ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hU : D.dep ≠ ⊥) :
    0 < liminf (fun ε => D.w2E (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) := by
  obtain ⟨c, hc, h⟩ := hG.w2E_twoScale_noncommuting hV hU
  exact (ENNReal.ofReal_pos.mpr hc).trans_le (le_liminf_of_le (by isBoundedDefault) h)

/-- **Theorem 3, exponent.** `α_{W₂} = 0` for every nontrivial geometric datum. Valdimarsson's
theorem is used only when `U ≠ 0`. -/
theorem IsGeom.stabExp_w2 (hV : D.dep ≠ ⊥ → ValdimarssonCharacterization ι V H) (hG : D.IsGeom)
    (hnt : D.dep ≠ ⊥ ∨ 2 ≤ D.r) : D.stabExp D.w2E = 0 := by
  have hC := (one_lt_sum_c hG.coisom hG.resolve hnt).le
  have key : ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      ENNReal.ofReal c ≤ D.w2E (twoScale V ε) := by
    by_cases hU : D.dep = ⊥
    · have hr : 2 ≤ D.r := hnt.resolve_left (fun h => h hU)
      have hm := commuting_transport_margin
      refine ⟨1 / 4, by norm_num, ?_⟩
      have h1 : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε + √ε < 1 / 10 :=
        tendsto_scaleSum.eventually (gt_mem_nhds (by norm_num))
      filter_upwards [eventually_small, h1] with ε hε hs
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hG.w2E_twoScale_commuting_ge hU hr hε.1 hε.2)
      linarith
    · exact hG.w2E_twoScale_noncommuting (hV hU) hU
  obtain ⟨c, hc, h⟩ := key
  refine stabExp_eq_zero hc (fun ε => twoScale V ε) ?_ ?_ (hG.tendsto_deficit_twoScale hC) h
  · filter_upwards [eventually_small] with ε hε using isAdm_twoScale hε.1 hε.2
  · filter_upwards [eventually_small] with ε hε
    exact deficit_nonneg (isAdm_twoScale hε.1 hε.2) hG.BL_ne_top

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
