module
public import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ZeroFrequency
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Zero-frequency Hankel Parseval identity (Lemma 1, Item 1)

Proves `hCont 0 = h0_val`, the value of the integral `h(0) = ∫₀^∞ 2 v H(v) dv`.
The planar functions `z ↦ α(‖z‖)` and `z ↦ z β(‖z‖)` have Fourier transforms of modulus
`π |G₀(π ‖ξ‖)|` and `π |G₁(π ‖ξ‖)|`, so the value follows from Plancherel's identity,
which is obtained from Fourier inversion of the autocorrelation at the origin.
-/

@[expose] public section
noncomputable section
namespace InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
open MeasureTheory Set Real
open scoped FourierTransform RealInnerProductSpace Convolution

/-! ### Plancherel for continuous compactly supported functions -/

private lemma fourier_conj_neg (f : ℂ → ℂ) (ξ : ℂ) :
    𝓕 (fun x => (starRingEnd ℂ) (f (-x))) ξ = (starRingEnd ℂ) (𝓕 f ξ) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_conj]
  have h := integral_neg_eq_self (fun x : ℂ =>
    Complex.exp (((-2 * π * ⟪x, ξ⟫ : ℝ) : ℂ) * Complex.I) • (starRingEnd ℂ) (f (-x))) volume
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
    inner_neg_left, neg_neg]
  congr 2
  push_cast
  ring

private lemma plancherel_of_compact {f : ℂ → ℂ} (hf : Continuous f) (hs : HasCompactSupport f)
    (hi : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2)) :
    (∫ ξ, ‖𝓕 f ξ‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  let g : ℂ → ℂ := fun x => (starRingEnd ℂ) (f (-x))
  have hg : Continuous g := Complex.continuous_conj.comp (hf.comp continuous_neg)
  have hgs : HasCompactSupport g :=
    (hs.comp_homeomorph (Homeomorph.neg ℂ)).comp_left (g := (starRingEnd ℂ)) (map_zero _)
  have hfi : Integrable f := hf.integrable_of_hasCompactSupport hs
  have hgi : Integrable g := hg.integrable_of_hasCompactSupport hgs
  let F : ℂ → ℂ := f ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] g
  have hFF : 𝓕 F = fun ξ => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    funext ξ
    have h := Real.fourier_mul_convolution_eq hfi hgi ξ
    rw [fourier_conj_neg, Complex.mul_conj'] at h
    simpa only [Complex.ofReal_pow] using h
  have hFc : Continuous F := hgs.continuous_convolution_right _ hfi.locallyIntegrable hg
  have hFi : Integrable F := hfi.integrable_convolution _ hgi
  have hFhat : Integrable (𝓕 F) := by rw [hFF]; exact hi.ofReal
  have h := congrFun (hFc.fourierInv_fourier_eq hFi hFhat) 0
  rw [Real.fourierInv_eq', hFF] at h
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul] at h
  have hF0 : F 0 = ∫ x, ((‖f x‖ ^ 2 : ℝ) : ℂ) := by
    change (∫ t, (ContinuousLinearMap.mul ℂ ℂ) (f t) (g (0 - t))) = _
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [ContinuousLinearMap.mul_apply', g, zero_sub, neg_neg, Complex.mul_conj',
      Complex.ofReal_pow]
  rw [hF0, integral_complex_ofReal, integral_complex_ofReal] at h
  exact_mod_cast h

/-! ### Angular integrals -/

private lemma integral_symmetric_even {f : ℝ → ℝ} (hf : Continuous f)
    (heven : ∀ θ, f (-θ) = f θ) :
    (∫ θ in -π..π, f θ) = 2 * ∫ θ in (0 : ℝ)..π, f θ := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-π) 0) (hf.intervalIntegrable 0 π)]
  have h := intervalIntegral.integral_comp_neg f (a := 0) (b := π)
  simp only [heven, neg_zero] at h
  rw [← h, two_mul]

private lemma integral_symmetric_odd {f : ℝ → ℝ} (hf : Continuous f)
    (hodd : ∀ θ, f (-θ) = - f θ) : (∫ θ in -π..π, f θ) = 0 := by
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-π) 0) (hf.intervalIntegrable 0 π)]
  have h := intervalIntegral.integral_comp_neg f (a := 0) (b := π)
  simp only [hodd, neg_zero, intervalIntegral.integral_neg] at h
  rw [← h, neg_add_cancel]

private lemma integral_half_circle_odd {f : ℝ → ℝ}
    (hodd : ∀ θ, f (π - θ) = - f θ) : (∫ θ in (0 : ℝ)..π, f θ) = 0 := by
  have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := π) f π
  simp only [sub_self, sub_zero, hodd, intervalIntegral.integral_neg] at h
  linarith

private lemma integral_re_im {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b) (u v : ℝ) :
    (∫ θ in u..v, ((a θ : ℝ) : ℂ) + ((b θ : ℝ) : ℂ) * Complex.I) =
      ((∫ θ in u..v, a θ : ℝ) : ℂ) + ((∫ θ in u..v, b θ : ℝ) : ℂ) * Complex.I := by
  have h1 : IntervalIntegrable (fun θ => ((a θ : ℝ) : ℂ)) volume u v :=
    (Complex.continuous_ofReal.comp ha).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ => ((b θ : ℝ) : ℂ) * Complex.I) volume u v :=
    ((Complex.continuous_ofReal.comp hb).mul continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- Unimodular kernel `exp(-i z cos θ)`. -/
private def angularKernel (z θ : ℝ) : ℂ :=
  Complex.exp (((-(z * Real.cos θ) : ℝ) : ℂ) * Complex.I)

private lemma angularKernel_eq (z θ : ℝ) :
    angularKernel z θ = ((Real.cos (z * Real.cos θ) : ℝ) : ℂ) +
      ((-Real.sin (z * Real.cos θ) : ℝ) : ℂ) * Complex.I := by
  unfold angularKernel
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]

private lemma continuous_angularKernel (z : ℝ) : Continuous (angularKernel z) := by
  unfold angularKernel; fun_prop

private lemma angular_integral_zero (z : ℝ) :
    (∫ θ in -π..π, angularKernel z θ) = ((2 * π * besselJ0 z : ℝ) : ℂ) := by
  simp_rw [angularKernel_eq]
  rw [integral_re_im (by fun_prop) (by fun_prop),
    integral_symmetric_even (f := fun θ => Real.cos (z * Real.cos θ)) (by fun_prop)
      (fun θ => by simp only [Real.cos_neg]),
    integral_symmetric_even (f := fun θ => -Real.sin (z * Real.cos θ)) (by fun_prop)
      (fun θ => by simp only [Real.cos_neg]),
    integral_half_circle_odd (f := fun θ => -Real.sin (z * Real.cos θ))
      (fun θ => by simp only [Real.cos_pi_sub, mul_neg, Real.sin_neg])]
  rw [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
  congr 1
  unfold besselJ0
  field_simp [Real.pi_ne_zero]

private lemma angular_integral_one (z : ℝ) :
    (∫ θ in -π..π, (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) *
      angularKernel z θ) = ((-(2 * π * besselJ1 z) : ℝ) : ℂ) * Complex.I := by
  have hprod (θ : ℝ) : (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) *
      angularKernel z θ =
      ((Real.cos θ * Real.cos (z * Real.cos θ) + Real.sin θ * Real.sin (z * Real.cos θ) : ℝ) : ℂ) +
      ((Real.sin θ * Real.cos (z * Real.cos θ) + -(Real.sin (z * Real.cos θ) * Real.cos θ) : ℝ) : ℂ)
        * Complex.I := by
    rw [angularKernel_eq]
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination (-((Real.sin θ : ℝ) : ℂ) * ((Real.sin (z * Real.cos θ) : ℝ) : ℂ)) *
      Complex.I_mul_I
  simp_rw [hprod]
  rw [integral_re_im (by fun_prop) (by fun_prop),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_symmetric_even (f := fun θ => Real.cos θ * Real.cos (z * Real.cos θ)) (by fun_prop)
      (fun θ => by simp only [Real.cos_neg]),
    integral_half_circle_odd (f := fun θ => Real.cos θ * Real.cos (z * Real.cos θ))
      (fun θ => by simp only [Real.cos_pi_sub, mul_neg, Real.cos_neg, neg_mul]),
    integral_symmetric_odd (f := fun θ => Real.sin θ * Real.sin (z * Real.cos θ)) (by fun_prop)
      (fun θ => by simp only [Real.cos_neg, Real.sin_neg, neg_mul]),
    integral_symmetric_odd (f := fun θ => Real.sin θ * Real.cos (z * Real.cos θ)) (by fun_prop)
      (fun θ => by simp only [Real.cos_neg, Real.sin_neg, neg_mul]),
    integral_symmetric_even (f := fun θ => -(Real.sin (z * Real.cos θ) * Real.cos θ))
      (by fun_prop) (fun θ => by simp only [Real.cos_neg]),
    intervalIntegral.integral_neg]
  rw [mul_zero, add_zero, Complex.ofReal_zero, zero_add, zero_add]
  congr 2
  unfold besselJ1
  field_simp [Real.pi_ne_zero]

private lemma integral_circle_shift {f : ℝ → ℂ} (hf : Function.Periodic f (2 * π)) (φ : ℝ) :
    (∫ θ in -π..π, f (θ - φ)) = ∫ θ in -π..π, f θ := by
  rw [intervalIntegral.integral_comp_sub_right f φ]
  have h := hf.intervalIntegral_add_eq (-π - φ) (-π)
  rw [show -π - φ + 2 * π = π - φ by ring, show -π + 2 * π = π by ring] at h
  exact h

private lemma angularKernel_periodic (z : ℝ) : Function.Periodic (angularKernel z) (2 * π) := by
  intro θ
  simp only [angularKernel, Real.cos_add_two_pi]

/-! ### Polar coordinates -/

private lemma integrable_polar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : Integrable f) :
    IntegrableOn (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p))
      (Ioi 0 ×ˢ Ioo (-π) π) := by
  let g : ℝ × ℝ → E := f ∘ Complex.measurableEquivRealProd.symm
  have hg : Integrable g :=
    (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hf
  have hg' : IntegrableOn g (polarCoord.symm '' polarCoord.target) := hg.integrableOn
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume
    polarCoord.open_target.measurableSet
    (fun p _ => (hasFDerivAt_polarCoord_symm p).hasFDerivWithinAt) polarCoord.symm.injOn] at hg'
  refine (integrableOn_congr_fun (fun p hp => ?_) polarCoord.open_target.measurableSet).mp hg'
  have hp1 : 0 < p.1 := hp.1
  simp only [det_fderivPolarCoordSymm, g, Function.comp_apply, abs_of_pos hp1,
    Complex.measurableEquivRealProd_symm_polarCoord_symm_apply]

private lemma integral_polar_iterated {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) (hf : Integrable f) :
    (∫ z, f z) = ∫ r in Ioi (0 : ℝ), ∫ θ in -π..π, r • f (Complex.polarCoord.symm (r, θ)) := by
  have h1 := Complex.integral_comp_polarCoord_symm f
  have h2 : (∫ p in polarCoord.target, p.1 • f (Complex.polarCoord.symm p)) =
      ∫ r in Ioi (0 : ℝ), ∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ)) :=
    setIntegral_prod (fun p : ℝ × ℝ => p.1 • f (Complex.polarCoord.symm p)) (integrable_polar hf)
  rw [← h1, h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ => ?_
  change (∫ θ in Ioo (-π) π, r • f (Complex.polarCoord.symm (r, θ))) =
    ∫ θ in -π..π, r • f (Complex.polarCoord.symm (r, θ))
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  exact (setIntegral_congr_set Ioo_ae_eq_Ioc)

private lemma integral_polar_radial (g : ℝ → ℝ) :
    (∫ z : ℂ, g ‖z‖) = π * ∫ r in Ioi (0 : ℝ), 2 * r * g r := by
  rw [← Complex.integral_comp_polarCoord_symm]
  have h1 : (∫ p in polarCoord.target, p.1 • g ‖Complex.polarCoord.symm p‖) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, (p.1 * g p.1) * (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := hp.1
    simp only [Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul, mul_one]
  have h2 := setIntegral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun r : ℝ => r * g r) (fun _ : ℝ => (1 : ℝ)) (Ioi 0) (Ioo (-π) π)
  rw [← Measure.volume_eq_prod] at h2
  rw [h1, h2]
  have h3 : (∫ _y in Ioo (-π) π, (1 : ℝ)) = 2 * π := by
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
    simp only [smul_eq_mul, mul_one]
    ring
  have h4 : (∫ r in Ioi (0 : ℝ), 2 * r * g r) = 2 * ∫ r in Ioi (0 : ℝ), r * g r := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun r => by ring)
  rw [h3, h4]
  ring

/-! ### Fourier transforms of the two planar profiles -/

private lemma inner_polar (r θ : ℝ) (ξ : ℂ) :
    ⟪Complex.polarCoord.symm (r, θ), ξ⟫ = r * ‖ξ‖ * Real.cos (θ - ξ.arg) := by
  have hre : ξ.re = ‖ξ‖ * Real.cos ξ.arg := (Complex.norm_mul_cos_arg ξ).symm
  have him : ξ.im = ‖ξ‖ * Real.sin ξ.arg := (Complex.norm_mul_sin_arg ξ).symm
  rw [Complex.inner, Complex.polarCoord_symm_apply, Real.cos_sub]
  simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.mul_re,
    Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  rw [hre, him]
  ring

private lemma fourier_kernel_polar (r θ : ℝ) (ξ : ℂ) :
    Complex.exp (((-2 * π * ⟪Complex.polarCoord.symm (r, θ), ξ⟫ : ℝ) : ℂ) * Complex.I) =
      angularKernel (2 * r * (π * ‖ξ‖)) (θ - ξ.arg) := by
  unfold angularKernel
  rw [inner_polar]
  congr 3
  ring

/-- Radial planar function `z ↦ α(‖z‖)`. -/
private def planeAlpha (z : ℂ) : ℂ := ((alphaProfile ‖z‖ : ℝ) : ℂ)

/-- Angular-momentum-one planar function `z ↦ z β(‖z‖)`. -/
private def planeBeta (z : ℂ) : ℂ := z * ((betaProfile ‖z‖ : ℝ) : ℂ)

private lemma alpha_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : alphaProfile r = 0 := by
  have h0 : (0 : ℝ) < rho0 := by norm_num [rho0]
  have h1 : 1 ≤ r / rho0 := (le_div_iff₀ h0).mpr (by norm_num [rho0]; linarith)
  have hb : 1 - (r / rho0) ^ 2 ≤ 0 := by nlinarith
  simp [alphaProfile, max_eq_left hb]

private lemma beta_zero_of_one_le {r : ℝ} (hr : 1 ≤ r) : betaProfile r = 0 := by
  have hb : 1 - r ^ 2 ≤ 0 := by nlinarith
  simp [betaProfile, max_eq_left hb]

private lemma continuous_planeAlpha : Continuous planeAlpha :=
  Complex.continuous_ofReal.comp (continuous_alphaProfile.comp continuous_norm)

private lemma continuous_planeBeta : Continuous planeBeta :=
  continuous_id.mul (Complex.continuous_ofReal.comp (continuous_betaProfile.comp continuous_norm))

private lemma compact_planeAlpha : HasCompactSupport planeAlpha :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
    have h : 1 ≤ ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le
    simp [planeAlpha, alpha_zero_of_one_le h]

private lemma compact_planeBeta : HasCompactSupport planeBeta :=
  HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun z hz => by
    have h : 1 ≤ ‖z‖ := by
      rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz; exact hz.le
    simp [planeBeta, beta_zero_of_one_le h]

private lemma integral_Ioi_eq_unit {f : ℝ → ℝ} (hf : ∀ r, 1 ≤ r → f r = 0) :
    (∫ r in Ioi (0 : ℝ), f r) = ∫ r in (0 : ℝ)..1, f r := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun r hr => hf r ?_)
  have h0 : 0 < r := hr.1
  by_contra h
  exact hr.2 ⟨h0, (not_le.mp h).le⟩

private lemma integrable_fourier_integrand {f : ℂ → ℂ} (hf : Integrable f) (ξ : ℂ) :
    Integrable (fun z : ℂ =>
      Complex.exp (((-2 * π * ⟪z, ξ⟫ : ℝ) : ℂ) * Complex.I) • f z) := by
  have hc : Continuous fun z : ℂ =>
      Complex.exp (((-2 * π * ⟪z, ξ⟫ : ℝ) : ℂ) * Complex.I) := by fun_prop
  refine hf.norm.mono' (hc.aestronglyMeasurable.smul hf.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun z => ?_
  rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma fourier_planeAlpha (ξ : ℂ) :
    𝓕 planeAlpha ξ = ((π * G0Cont (π * ‖ξ‖) : ℝ) : ℂ) := by
  have hi := continuous_planeAlpha.integrable_of_hasCompactSupport (μ := volume) compact_planeAlpha
  rw [Real.fourier_eq', integral_polar_iterated _ (integrable_fourier_integrand hi ξ)]
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in -π..π, r • (Complex.exp
        (((-2 * π * ⟪Complex.polarCoord.symm (r, θ), ξ⟫ : ℝ) : ℂ) * Complex.I) •
          planeAlpha (Complex.polarCoord.symm (r, θ)))) =
      ((π * (2 * r * alphaProfile r * besselJ0 (2 * r * (π * ‖ξ‖))) : ℝ) : ℂ) := by
    intro r hr
    have hr0 : 0 < r := hr
    have hpt (θ : ℝ) : r • (Complex.exp
        (((-2 * π * ⟪Complex.polarCoord.symm (r, θ), ξ⟫ : ℝ) : ℂ) * Complex.I) •
          planeAlpha (Complex.polarCoord.symm (r, θ))) =
        ((r * alphaProfile r : ℝ) : ℂ) * angularKernel (2 * r * (π * ‖ξ‖)) (θ - ξ.arg) := by
      rw [fourier_kernel_polar, planeAlpha, Complex.norm_polarCoord_symm, abs_of_pos hr0]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul,
      integral_circle_shift (angularKernel_periodic _), angular_integral_zero]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_complex_ofReal, integral_const_mul,
    integral_Ioi_eq_unit (fun r hr => by rw [alpha_zero_of_one_le hr]; ring)]
  rfl

private lemma fourier_planeBeta (ξ : ℂ) :
    𝓕 planeBeta ξ = (((Real.cos ξ.arg : ℝ) : ℂ) + ((Real.sin ξ.arg : ℝ) : ℂ) * Complex.I) *
      (-Complex.I) * ((π * G1Cont (π * ‖ξ‖) : ℝ) : ℂ) := by
  have hi := continuous_planeBeta.integrable_of_hasCompactSupport (μ := volume) compact_planeBeta
  rw [Real.fourier_eq', integral_polar_iterated _ (integrable_fourier_integrand hi ξ)]
  set e : ℂ := ((Real.cos ξ.arg : ℝ) : ℂ) + ((Real.sin ξ.arg : ℝ) : ℂ) * Complex.I with he
  have hrot (θ : ℝ) : ((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I =
      e * (((Real.cos (θ - ξ.arg) : ℝ) : ℂ) + ((Real.sin (θ - ξ.arg) : ℝ) : ℂ) * Complex.I) := by
    have h1 (t : ℝ) : ((Real.cos t : ℝ) : ℂ) + ((Real.sin t : ℝ) : ℂ) * Complex.I =
        Complex.exp ((t : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    rw [he, h1, h1, h1, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hinner : ∀ r ∈ Ioi (0 : ℝ),
      (∫ θ in -π..π, r • (Complex.exp
        (((-2 * π * ⟪Complex.polarCoord.symm (r, θ), ξ⟫ : ℝ) : ℂ) * Complex.I) •
          planeBeta (Complex.polarCoord.symm (r, θ)))) =
      (e * (-Complex.I)) *
        ((π * (2 * r ^ 2 * betaProfile r * besselJ1 (2 * r * (π * ‖ξ‖))) : ℝ) : ℂ) := by
    intro r hr
    have hr0 : 0 < r := hr
    let Φ : ℝ → ℂ := fun θ => (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) *
      angularKernel (2 * r * (π * ‖ξ‖)) θ
    have hΦ : Function.Periodic Φ (2 * π) := fun θ => by
      simp only [Φ, Real.cos_add_two_pi, Real.sin_add_two_pi, angularKernel_periodic _ θ]
    have hpt (θ : ℝ) : r • (Complex.exp
        (((-2 * π * ⟪Complex.polarCoord.symm (r, θ), ξ⟫ : ℝ) : ℂ) * Complex.I) •
          planeBeta (Complex.polarCoord.symm (r, θ))) =
        (((r ^ 2 * betaProfile r : ℝ) : ℂ) * e) * Φ (θ - ξ.arg) := by
      rw [fourier_kernel_polar, planeBeta, Complex.norm_polarCoord_symm, abs_of_pos hr0,
        Complex.polarCoord_symm_apply]
      dsimp only [Φ]
      rw [hrot θ]
      simp only [Complex.real_smul, smul_eq_mul]
      push_cast
      ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_const_mul, integral_circle_shift hΦ]
    change _ * (∫ θ in -π..π, (((Real.cos θ : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I) *
      angularKernel (2 * r * (π * ‖ξ‖)) θ) = _
    rw [angular_integral_one]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, integral_complex_ofReal,
    integral_const_mul, integral_Ioi_eq_unit (fun r hr => by rw [beta_zero_of_one_le hr]; ring)]
  rfl

/-! ### The Parseval identity -/

private lemma norm_sq_fourier_planeAlpha (ξ : ℂ) :
    ‖𝓕 planeAlpha ξ‖ ^ 2 = π ^ 2 * G0Cont (π * ‖ξ‖) ^ 2 := by
  rw [fourier_planeAlpha, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

private lemma norm_sq_fourier_planeBeta (ξ : ℂ) :
    ‖𝓕 planeBeta ξ‖ ^ 2 = π ^ 2 * G1Cont (π * ‖ξ‖) ^ 2 := by
  have he : ‖((Real.cos ξ.arg : ℝ) : ℂ) + ((Real.sin ξ.arg : ℝ) : ℂ) * Complex.I‖ = 1 := by
    have h := Complex.norm_exp_ofReal_mul_I ξ.arg
    rwa [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
  rw [fourier_planeBeta, norm_mul, norm_mul, he, norm_neg, Complex.norm_I, one_mul, one_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]

private lemma integrable_of_decay {f : ℂ → ℂ} (hf : Integrable f) {C : ℝ}
    (hC : ∀ ξ, ‖𝓕 f ξ‖ ^ 2 ≤ C / (1 + ‖ξ‖ ^ 2) ^ 2) : Integrable (fun ξ => ‖𝓕 f ξ‖ ^ 2) := by
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (by exact continuous_inner) hf
  have hdom : Integrable (fun ξ : ℂ => C * ((1 : ℝ) + ‖ξ‖ ^ 2) ^ (-(4 : ℝ) / 2)) :=
    (integrable_rpow_neg_one_add_norm_sq (E := ℂ) (μ := volume) (r := 4)
      (by rw [Complex.finrank_real_complex]; norm_num)).const_mul C
  refine hdom.mono' (hcont.norm.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (hC ξ).trans_eq ?_
  rw [show (-(4 : ℝ) / 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
    Real.rpow_natCast, div_eq_mul_inv]

private lemma decay_scale (ρ C g : ℝ) (hC : 0 ≤ C) (hg : |g| ≤ C / (1 + (π * ρ) ^ 2)) :
    π ^ 2 * g ^ 2 ≤ (π ^ 2 * C ^ 2) / (1 + ρ ^ 2) ^ 2 := by
  have hπ : 1 ≤ π := by linarith [Real.pi_gt_three]
  have h1 : |g| ≤ C / (1 + ρ ^ 2) := by
    refine hg.trans (div_le_div_of_nonneg_left hC (by positivity) ?_)
    have : 1 ≤ π ^ 2 := one_le_pow₀ hπ
    rw [mul_pow]
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (sq_nonneg ρ)]
  have h2 : g ^ 2 ≤ (C / (1 + ρ ^ 2)) ^ 2 := by
    rw [← sq_abs g]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Hankel Parseval at frequency zero.** The weighted energy of `(G₀, G₁)` equals the
weighted energy of the radial profiles `(α, β)`. -/
theorem hankel_parseval_zero :
    hCont 0 = (∫ r in (0 : ℝ)..1, 2 * r * alphaProfile r ^ 2) +
      ∫ r in (0 : ℝ)..1, 2 * r ^ 3 * betaProfile r ^ 2 := by
  have ha := continuous_planeAlpha.integrable_of_hasCompactSupport (μ := volume) compact_planeAlpha
  have hb := continuous_planeBeta.integrable_of_hasCompactSupport (μ := volume) compact_planeBeta
  have hai : Integrable (fun ξ => ‖𝓕 planeAlpha ξ‖ ^ 2) :=
    integrable_of_decay ha (C := π ^ 2 * 1050 ^ 2) fun ξ => by
      rw [norm_sq_fourier_planeAlpha]
      exact decay_scale ‖ξ‖ 1050 _ (by norm_num) (abs_G0Cont_le _)
  have hbi : Integrable (fun ξ => ‖𝓕 planeBeta ξ‖ ^ 2) :=
    integrable_of_decay hb (C := π ^ 2 * 1020 ^ 2) fun ξ => by
      rw [norm_sq_fourier_planeBeta]
      exact decay_scale ‖ξ‖ 1020 _ (by norm_num) (abs_G1Cont_le _)
  have hPa := plancherel_of_compact continuous_planeAlpha compact_planeAlpha hai
  have hPb := plancherel_of_compact continuous_planeBeta compact_planeBeta hbi
  -- spatial side
  have hSa : (∫ x, ‖planeAlpha x‖ ^ 2) = π * ∫ r in (0 : ℝ)..1, 2 * r * alphaProfile r ^ 2 := by
    have h := integral_polar_radial (fun r => alphaProfile r ^ 2)
    rw [integral_Ioi_eq_unit (fun r hr => by rw [alpha_zero_of_one_le hr]; ring)] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [planeAlpha, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hSb : (∫ x, ‖planeBeta x‖ ^ 2) = π * ∫ r in (0 : ℝ)..1, 2 * r ^ 3 * betaProfile r ^ 2 := by
    have h := integral_polar_radial (fun r => r ^ 2 * betaProfile r ^ 2)
    rw [integral_Ioi_eq_unit (fun r hr => by rw [beta_zero_of_one_le hr]; ring)] at h
    have h' : (∫ r in (0 : ℝ)..1, 2 * r * (r ^ 2 * betaProfile r ^ 2)) =
        ∫ r in (0 : ℝ)..1, 2 * r ^ 3 * betaProfile r ^ 2 :=
      intervalIntegral.integral_congr fun r _ => by ring
    rw [← h', ← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [planeBeta, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  -- frequency side
  have hF : (∫ ξ, ‖𝓕 planeAlpha ξ‖ ^ 2) + (∫ ξ, ‖𝓕 planeBeta ξ‖ ^ 2) = π * hCont 0 := by
    rw [← integral_add hai hbi]
    have h1 : (∫ ξ : ℂ, (‖𝓕 planeAlpha ξ‖ ^ 2 + ‖𝓕 planeBeta ξ‖ ^ 2)) =
        ∫ ξ : ℂ, (fun r : ℝ => π ^ 2 * (G0Cont (π * r) ^ 2 + G1Cont (π * r) ^ 2)) ‖ξ‖ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      simp only [norm_sq_fourier_planeAlpha, norm_sq_fourier_planeBeta]
      ring
    rw [h1, integral_polar_radial (fun r : ℝ => π ^ 2 * (G0Cont (π * r) ^ 2 + G1Cont (π * r) ^ 2)),
      hCont_zero_eq_energy]
    congr 1
    have h2 := integral_comp_mul_left_Ioi'
      (fun v : ℝ => 2 * v * (G0Cont v ^ 2 + G1Cont v ^ 2)) 0 Real.pi_pos
    rw [mul_zero, smul_eq_mul, ← integral_const_mul] at h2
    rw [← h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  have hπ : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  apply mul_left_cancel₀ hπ
  rw [← hF, hPa, hPb, hSa, hSb]
  ring

/-- **Lemma 1, Item 1, as an integral:** `h(0) = ∫₀^∞ 2 v H(v) dv = 16493986 / 1225125`. -/
theorem hCont_zero : hCont 0 = h0_val := by
  rw [hankel_parseval_zero, ← profile_energy_eq_h0_val]
  congr 1
  have hc : Continuous (fun r : ℝ => 2 * r * alphaProfile r ^ 2) :=
    (by fun_prop : Continuous fun r : ℝ => 2 * r).mul (continuous_alphaProfile.pow 2)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 rho0) (hc.intervalIntegrable rho0 1)]
  have ht : (∫ r in rho0..1, 2 * r * alphaProfile r ^ 2) = 0 := by
    rw [← intervalIntegral.integral_zero (a := rho0) (b := (1 : ℝ))]
    refine intervalIntegral.integral_congr fun r hr => ?_
    rw [uIcc_of_le (by norm_num [rho0] : rho0 ≤ 1)] at hr
    have h0 : (0 : ℝ) < rho0 := by norm_num [rho0]
    have h1 : 1 ≤ r / rho0 := (le_div_iff₀ h0).mpr (by simpa using hr.1)
    have hbase : 1 - (r / rho0) ^ 2 ≤ 0 := by nlinarith
    simp [alphaProfile, max_eq_left hbase]
  rw [ht, add_zero]

/-- **Lemma 1, Item 1 (exact constants as integrals).** -/
theorem lem_cert_dual_item1_integrals :
    HCont 0 = (56350 / 29403 : ℝ) ^ 2 ∧ hCont 0 = 16493986 / 1225125 ∧
      4 * HCont 0 / hCont 0 = Cstar := by
  rw [HCont_zero, hCont_zero]
  exact ⟨lem_cert_dual_item1.2.1, lem_cert_dual_item1.2.2.1, lem_cert_dual_item1.2.2.2.1⟩

end InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds
