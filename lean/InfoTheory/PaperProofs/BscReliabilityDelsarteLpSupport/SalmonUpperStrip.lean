import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Lean.Util.CollectAxioms

/-!
# The upper-branch Salmon derivative on the full strip

The upper-branch integral uses the principal square root and the original denominator
`t² + w²`. Its endpoint density has an integrable square-root singularity.
-/

noncomputable section

namespace InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Set Filter MeasureTheory ComplexOrder
open scoped Topology

/-- The full strip used in the upper-branch Schwarz–Pick argument. -/
def salmonUpperStrip : Set ℂ := {lam | |lam.im| < Real.pi / 4}

/-- The real weight in the upper-branch integral. -/
def salmonUpperDensity (c t : ℝ) : ℝ := Real.sqrt (t ^ 2 - 1) / Real.sqrt (t ^ 2 - c ^ 2)

/-- The Stieltjes integral before composition with `w ↦ w²`. -/
def salmonUpperIntegral (c : ℝ) (a : ℂ) : ℂ :=
  ∫ t : ℝ in Ioi c, (salmonUpperDensity c t : ℂ) / ((t : ℂ) ^ 2 + a)

/-- The upper branch `c > 1` of the printed derivative formula `D(w)`. -/
def salmonUpperDerivative (c : ℝ) (w : ℂ) : ℂ :=
  (2 / (Real.pi : ℂ)) * Complex.sqrt (w ^ 2 + (c : ℂ) ^ 2) * salmonUpperIntegral c (w ^ 2)

private lemma complex_sinh_parts (z : ℂ) : Complex.sinh z =
    (↑(Real.sinh z.re * Real.cos z.im) : ℂ) +
      (↑(Real.cosh z.re * Real.sin z.im) : ℂ) * Complex.I := by
  conv_lhs =>
    rw [← Complex.re_add_im z, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I,
      ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  ring

private lemma re_complex_sinh (z : ℂ) : (Complex.sinh z).re = Real.sinh z.re * Real.cos z.im := by
  simp only [complex_sinh_parts, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]

private lemma im_complex_sinh (z : ℂ) : (Complex.sinh z).im = Real.cosh z.re * Real.sin z.im := by
  simp only [complex_sinh_parts, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add]

private lemma re_two_mul_complex (z : ℂ) : (2 * z).re = 2 * z.re := by
  rw [two_mul, Complex.add_re, two_mul]

private lemma im_two_mul_complex (z : ℂ) : (2 * z).im = 2 * z.im := by
  rw [two_mul, Complex.add_im, two_mul]

private lemma salmon_strip_cos_pos {lam : ℂ} (hlam : lam ∈ salmonUpperStrip) :
    0 < Real.cos (2 * lam).im := by
  have hlam' : |lam.im| < Real.pi / 4 := hlam
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hlam'
  rw [im_two_mul_complex]
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩

/-- On the positive half of the strip, `sinh (2λ)` has positive real part. -/
theorem salmon_sinh_two_re_pos {lam : ℂ} (hlam : lam ∈ salmonUpperStrip) (hlamre : 0 < lam.re) :
    0 < (Complex.sinh (2 * lam)).re := by
  rw [re_complex_sinh, re_two_mul_complex]
  exact mul_pos (Real.sinh_pos_iff.mpr (by linarith)) (salmon_strip_cos_pos hlam)

/-- The full strip misses the two imaginary rays starting at `± I`. -/
theorem salmon_sinh_two_abs_im_lt_of_re_zero {lam : ℂ} (hlam : lam ∈ salmonUpperStrip)
    (hre : (Complex.sinh (2 * lam)).re = 0) : |(Complex.sinh (2 * lam)).im| < 1 := by
  rw [re_complex_sinh] at hre
  have hsinh : Real.sinh (2 * lam).re = 0 :=
    (mul_eq_zero.mp hre).resolve_right (salmon_strip_cos_pos hlam).ne'
  have hx : (2 * lam).re = 0 := Real.sinh_eq_zero.mp hsinh
  rw [im_complex_sinh, hx, Real.cosh_zero, one_mul]
  apply (sq_lt_one_iff_abs_lt_one _).mp
  nlinarith [Real.sin_sq_add_cos_sq (2 * lam).im, sq_pos_of_pos (salmon_strip_cos_pos hlam)]

/-- The principal square-root argument and all denominators above `t = c` avoid
 the nonpositive real axis on the full strip. -/
theorem salmon_upper_square_add_mem_slitPlane {c : ℝ} (hc : 1 < c) {lam : ℂ}
    (hlam : lam ∈ salmonUpperStrip) :
    Complex.sinh (2 * lam) ^ 2 + (c : ℂ) ^ 2 ∈ Complex.slitPlane := by
  let w := Complex.sinh (2 * lam)
  have hs : 1 < c ^ 2 := by nlinarith [mul_pos (sub_pos.mpr hc) (show 0 < c + 1 by linarith)]
  have hre : (w ^ 2 + (c : ℂ) ^ 2).re = w.re ^ 2 - w.im ^ 2 + c ^ 2 := by
    simp [pow_two, Complex.add_re, Complex.mul_re]
  have him : (w ^ 2 + (c : ℂ) ^ 2).im = 2 * w.re * w.im := by
    simp [pow_two, Complex.add_im, Complex.mul_im]
    ring
  change w ^ 2 + (c : ℂ) ^ 2 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff, hre, him]
  by_cases hz : w.re = 0
  · left
    have hw : w.im ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr
      (salmon_sinh_two_abs_im_lt_of_re_zero hlam hz).le
    rw [hz]
    nlinarith
  · by_cases hi : w.im = 0
    · left
      rw [hi]
      nlinarith [sq_nonneg w.re]
    · right
      exact mul_ne_zero (mul_ne_zero (by norm_num) hz) hi

/-- No denominator in the printed integral vanishes on the full strip. -/
theorem salmon_upper_denominator_ne_zero {c t : ℝ} (hc : 1 < c) (ht : c ≤ t) {lam : ℂ}
    (hlam : lam ∈ salmonUpperStrip) : (t : ℂ) ^ 2 + Complex.sinh (2 * lam) ^ 2 ≠ 0 := by
  rw [add_comm]
  exact Complex.slitPlane_ne_zero (salmon_upper_square_add_mem_slitPlane (hc.trans_le ht) hlam)

/-- The principal square root agrees with the positive real root on the real axis. -/
theorem salmon_upper_sqrt_of_real (c w : ℝ) :
    Complex.sqrt ((w : ℂ) ^ 2 + (c : ℂ) ^ 2) = (Real.sqrt (w ^ 2 + c ^ 2) : ℂ) := by
  rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add]
  have h : (0 : ℂ) ≤ ((w ^ 2 + c ^ 2 : ℝ) : ℂ) :=
    RCLike.nonneg_iff_exists_ofReal.mpr ⟨w ^ 2 + c ^ 2, by positivity, rfl⟩
  simpa only [Complex.ofReal_re] using Complex.sqrt_of_nonneg h

/-- The upper branch is even, with the same square-root branch on both sides. -/
theorem salmon_upperDerivative_even (c : ℝ) (w : ℂ) :
    salmonUpperDerivative c (-w) = salmonUpperDerivative c w := by
  simp [salmonUpperDerivative]

/-- Removing the singular endpoint does not change the integral. -/
theorem salmon_upperIntegral_eq_Ici (c : ℝ) (a : ℂ) :
    salmonUpperIntegral c a =
      ∫ t : ℝ in Ici c, (salmonUpperDensity c t : ℂ) / ((t : ℂ) ^ 2 + a) :=
  integral_Ici_eq_integral_Ioi.symm

/-- On real arguments the formula is the lift of the corresponding real integral. -/
theorem salmon_upperDerivative_ofReal (c w : ℝ) :
    salmonUpperDerivative c (w : ℂ) =
      (↑((2 / Real.pi) * Real.sqrt (w ^ 2 + c ^ 2) *
        ∫ t : ℝ in Ioi c, salmonUpperDensity c t / (t ^ 2 + w ^ 2)) : ℂ) := by
  have hI : salmonUpperIntegral c ((w : ℂ) ^ 2) =
      (↑(∫ t : ℝ in Ioi c, salmonUpperDensity c t / (t ^ 2 + w ^ 2)) : ℂ) := by
    unfold salmonUpperIntegral
    simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_div]
    exact integral_complex_ofReal
  unfold salmonUpperDerivative
  rw [salmon_upper_sqrt_of_real, hI]
  push_cast
  rfl

private def upperEnvelope (c t : ℝ) : ℝ := salmonUpperDensity c t / t ^ 2

private lemma upperEnvelope_nonneg (c t : ℝ) : 0 ≤ upperEnvelope c t := by
  unfold upperEnvelope salmonUpperDensity
  positivity

private lemma upperEnvelope_measurable (c : ℝ) : Measurable (upperEnvelope c) := by
  unfold upperEnvelope salmonUpperDensity
  fun_prop

private lemma upperEnvelope_le_inv_mul {c t s : ℝ} (hc : 1 < c) (ht : c < t)
    (hs : 0 < s) (hden : s ≤ Real.sqrt (t ^ 2 - c ^ 2)) :
    upperEnvelope c t ≤ 1 / (t * s) := by
  have ht0 : 0 < t := by linarith
  have ht2 : 0 < t ^ 2 := by positivity
  have hnum : Real.sqrt (t ^ 2 - 1) ≤ t :=
    Real.sqrt_le_iff.mpr ⟨ht0.le, by linarith⟩
  unfold upperEnvelope salmonUpperDensity
  rw [div_div]
  calc
    _ ≤ t / (Real.sqrt (t ^ 2 - c ^ 2) * t ^ 2) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ ≤ t / (s * t ^ 2) :=
      div_le_div_of_nonneg_left ht0.le (mul_pos hs ht2) (mul_le_mul_of_nonneg_right hden ht2.le)
    _ = _ := by field_simp [ht0.ne', hs.ne']

private lemma upperEnvelope_near_le {c t : ℝ} (hc : 1 < c) (ht : c < t) :
    upperEnvelope c t ≤ (t - c) ^ (-(1 / 2) : ℝ) := by
  have htc : 0 < t - c := sub_pos.mpr ht
  have htc1 : t - c ≤ t ^ 2 - c ^ 2 := by
    nlinarith [mul_nonneg htc.le (show 0 ≤ t + c - 1 by linarith)]
  have hs : 0 < Real.sqrt (t - c) := Real.sqrt_pos.mpr htc
  have hm : Real.sqrt (t - c) ≤ t * Real.sqrt (t - c) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ t by linarith) hs.le
  calc
    _ ≤ 1 / (t * Real.sqrt (t - c)) := upperEnvelope_le_inv_mul hc ht hs (Real.sqrt_le_sqrt htc1)
    _ ≤ 1 / Real.sqrt (t - c) := one_div_le_one_div_of_le hs hm
    _ = _ := by rw [Real.rpow_neg htc.le, ← Real.sqrt_eq_rpow, one_div]

private lemma upperEnvelope_far_le {c t : ℝ} (hc : 1 < c) (ht : c < t) :
    upperEnvelope c t ≤ (t - c) ^ (-2 : ℝ) := by
  have htc : 0 < t - c := sub_pos.mpr ht
  have hsq : (t - c) ^ 2 ≤ t ^ 2 - c ^ 2 := by
    nlinarith [mul_nonneg htc.le (show 0 ≤ c by linarith)]
  have hden := Real.le_sqrt_of_sq_le hsq
  have hm : (t - c) ^ 2 ≤ t * (t - c) := by
    nlinarith [mul_nonneg htc.le (show 0 ≤ c by linarith)]
  calc
    _ ≤ 1 / (t * (t - c)) := upperEnvelope_le_inv_mul hc ht htc hden
    _ ≤ 1 / (t - c) ^ (2 : ℕ) := one_div_le_one_div_of_le (by positivity) hm
    _ = _ := by
      rw [Real.rpow_neg htc.le, Real.rpow_two, one_div]

private lemma upperEnvelope_integrableOn {c : ℝ} (hc : 1 < c) :
    IntegrableOn (upperEnvelope c) (Ioi c) := by
  have hNear : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hNear' : IntervalIntegrable (fun t : ℝ => (t - c) ^ (-(1 / 2) : ℝ)) volume c (c + 1) := by
    simpa [add_comm] using hNear.comp_sub_right c
  have hFar : IntegrableOn (fun t : ℝ => (t - c) ^ (-2 : ℝ)) (Ioi (c + 1)) := by
    simpa only [sub_eq_add_neg] using
      (integrableOn_add_rpow_Ioi_of_lt (a := -2) (c := c + 1) (m := -c) (by norm_num) (by linarith))
  have hNearBound : IntegrableOn (upperEnvelope c) (Ioc c (c + 1)) := by
    refine Integrable.mono' hNear'.1 (upperEnvelope_measurable c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (upperEnvelope_nonneg c t)]
    exact upperEnvelope_near_le hc ht.1
  have hFarBound : IntegrableOn (upperEnvelope c) (Ioi (c + 1)) := by
    refine Integrable.mono' hFar (upperEnvelope_measurable c).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (upperEnvelope_nonneg c t)]
    exact upperEnvelope_far_le hc (lt_trans (show c < c + 1 by linarith) ht)
  rw [← Ioc_union_Ioi_eq_Ioi (show c ≤ c + 1 by linarith)]
  exact hNearBound.union hFarBound

/-- Uniform local lower bound on the printed denominator. Compactness is applied to
 `t⁻² ∈ [0,c⁻²]`, so the bound is simultaneous for the whole unbounded ray. -/
theorem weighted_stieltjes_denominator_local {c : ℝ} (hc : 0 < c) {a : ℂ}
    (ha : a + (c : ℂ) ^ 2 ∈ Complex.slitPlane) :
    ∃ m > 0, ∃ δ > 0, ∀ b ∈ Metric.ball a δ, ∀ t : ℝ, c ≤ t →
      m * t ^ 2 ≤ ‖(t : ℂ) ^ 2 + b‖ := by
  let K := Icc (0 : ℝ) (c ^ 2)⁻¹
  let f (s : ℝ) := ‖(1 : ℂ) + (s : ℂ) * a‖
  have hc2 : 0 < c ^ 2 := by positivity
  have hKne : K.Nonempty := ⟨0, le_rfl, inv_nonneg.mpr hc2.le⟩
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨s₀, hs₀, hs_min⟩ := (isCompact_Icc : IsCompact K).exists_isMinOn hKne hf.continuousOn
  have hpositive (s : ℝ) (hs : s ∈ K) : 0 < f s := by
    apply norm_pos_iff.mpr
    intro hzero
    have hs0 : 0 < s := by
      rcases hs.1.eq_or_lt with heq | hlt
      · simp [← heq] at hzero
      · exact hlt
    have hre := congrArg Complex.re hzero
    have him := congrArg Complex.im hzero
    simp only [Complex.add_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero] at hre
    simp only [Complex.add_im, Complex.mul_im, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, zero_add, add_zero] at him
    have hai : a.im = 0 := (mul_eq_zero.mp him).resolve_left hs0.ne'
    have hs_le : s * c ^ 2 ≤ 1 :=
      (le_div_iff₀ hc2).mp (by simpa only [one_div] using hs.2)
    have hae : a.re + c ^ 2 ≤ 0 := by
      by_contra! hpos
      nlinarith [mul_pos hs0 hpos]
    rcases Complex.mem_slitPlane_iff.mp ha with h | h
    · simp [Complex.add_re, pow_two, Complex.mul_re] at h
      nlinarith
    · exact h (by simp [Complex.add_im, pow_two, Complex.mul_im, hai])
  let m := f s₀ / 2
  have hm : 0 < m := by dsimp [m]; linarith [hpositive s₀ hs₀]
  let δ := m * c ^ 2
  have hδ : 0 < δ := mul_pos hm hc2
  refine ⟨m, hm, δ, hδ, fun b hb t ht => ?_⟩
  have ht0 := hc.trans_le ht
  have ht2 : 0 < t ^ 2 := by positivity
  let s := (t ^ 2)⁻¹
  have hs : s ∈ K := ⟨inv_nonneg.mpr ht2.le,
    (inv_le_inv₀ ht2 hc2).mpr (by nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ t + c by linarith)])⟩
  have hf_min : 2 * m ≤ f s := by
    have h : f s₀ ≤ f s := hs_min hs
    dsimp [m]
    linarith
  have hdist : ‖b - a‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using hb
  have hpert : s * ‖b - a‖ ≤ m := by
    calc
      _ ≤ s * δ := mul_le_mul_of_nonneg_left hdist.le hs.1
      _ ≤ (c ^ 2)⁻¹ * δ := mul_le_mul_of_nonneg_right hs.2 hδ.le
      _ = _ := by dsimp [δ]; field_simp [hc2.ne']
  have htriangle : f s ≤ ‖1 + (s : ℂ) * b‖ + s * ‖b - a‖ := by
    unfold f
    calc
      _ = ‖(1 + (s : ℂ) * b) + (s : ℂ) * (a - b)‖ := by congr 1; ring
      _ ≤ ‖1 + (s : ℂ) * b‖ + ‖(s : ℂ) * (a - b)‖ := norm_add_le _ _
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs.1, norm_sub_rev]
  have hlow : m ≤ ‖1 + (s : ℂ) * b‖ := by linarith
  have hst : s * t ^ 2 = 1 := inv_mul_cancel₀ ht2.ne'
  have hst' : (s : ℂ) * (t : ℂ) ^ 2 = 1 := by exact_mod_cast hst
  have hscale : ‖1 + (s : ℂ) * b‖ = s * ‖(t : ℂ) ^ 2 + b‖ := by
    calc
      _ = ‖(s : ℂ) * ((t : ℂ) ^ 2 + b)‖ := by congr 1; rw [mul_add, hst']
      _ = _ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
  rw [hscale] at hlow
  calc
    _ ≤ (s * ‖(t : ℂ) ^ 2 + b‖) * t ^ 2 := mul_le_mul_of_nonneg_right hlow ht2.le
    _ = _ := by rw [mul_comm s, mul_assoc, hst, mul_one]

/-- The weighted Stieltjes kernel and its parameter derivative are dominated locally
by multiples of the integrable envelope `ρ(t)/t²`. -/
theorem weighted_stieltjes_differentiableAt {c : ℝ} (hc : 1 ≤ c) {a : ℂ}
    (ha : a + (c : ℂ) ^ 2 ∈ Complex.slitPlane) {ρ : ℝ → ℝ} (hρm : Measurable ρ)
    (hρ : ∀ t, 0 ≤ ρ t) (henv : IntegrableOn (fun t => ρ t / t ^ 2) (Ioi c)) :
    DifferentiableAt ℂ (fun b => ∫ t : ℝ in Ioi c, (ρ t : ℂ) / ((t : ℂ) ^ 2 + b)) a := by
  obtain ⟨m, hm, δ, hδ, hlocal⟩ := weighted_stieltjes_denominator_local (by linarith) ha
  let μ := volume.restrict (Ioi c)
  let F (b : ℂ) (t : ℝ) := (ρ t : ℂ) / ((t : ℂ) ^ 2 + b)
  let F' (b : ℂ) (t : ℝ) := -(ρ t : ℂ) / ((t : ℂ) ^ 2 + b) ^ 2
  have hF_meas (b : ℂ) : Measurable (F b) := by unfold F; fun_prop
  have hF'_meas (b : ℂ) : Measurable (F' b) := by unfold F'; fun_prop
  have hμ : ∀ᵐ t ∂μ, c < t := ae_restrict_mem measurableSet_Ioi
  have hF_int : Integrable (F a) μ := by
    refine (henv.const_mul m⁻¹).mono' (hF_meas a).aestronglyMeasurable ?_
    filter_upwards [hμ] with t ht
    have ht0 : 0 < t := by linarith
    have hden := hlocal a (Metric.mem_ball_self hδ) t ht.le
    change ‖(ρ t : ℂ) / ((t : ℂ) ^ 2 + a)‖ ≤ m⁻¹ * (ρ t / t ^ 2)
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ t)]
    calc
      _ ≤ ρ t / (m * t ^ 2) :=
        div_le_div_of_nonneg_left (hρ t) (by positivity) hden
      _ = _ := by field_simp [hm.ne', ht0.ne']
  have hbound : ∀ᵐ t ∂μ, ∀ b ∈ Metric.ball a δ,
      ‖F' b t‖ ≤ (m ^ 2)⁻¹ * (ρ t / t ^ 2) := by
    filter_upwards [hμ] with t ht b hb
    have ht1 := hc.trans_lt ht
    have ht0 : 0 < t := by linarith
    have ht2 : 1 ≤ t ^ 2 := by nlinarith
    have hden := hlocal b hb t ht.le
    have ht4 : t ^ 2 ≤ (t ^ 2) ^ 2 := by
      nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr ht2)]
    have hden_sq : m ^ 2 * t ^ 2 ≤ ‖(t : ℂ) ^ 2 + b‖ ^ 2 := by
      calc
        _ ≤ m ^ 2 * (t ^ 2) ^ 2 := mul_le_mul_of_nonneg_left ht4 (sq_nonneg m)
        _ = (m * t ^ 2) ^ 2 := by ring
        _ ≤ _ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mpr hden
    change ‖-(ρ t : ℂ) / ((t : ℂ) ^ 2 + b) ^ 2‖ ≤ (m ^ 2)⁻¹ * (ρ t / t ^ 2)
    rw [norm_div, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hρ t), norm_pow]
    calc
      _ ≤ ρ t / (m ^ 2 * t ^ 2) :=
        div_le_div_of_nonneg_left (hρ t) (by positivity) hden_sq
      _ = _ := by field_simp [hm.ne', ht0.ne']
  have hdiff : ∀ᵐ t ∂μ, ∀ b ∈ Metric.ball a δ, HasDerivAt (fun b => F b t) (F' b t) b := by
    filter_upwards [hμ] with t ht b hb
    have ht0 : 0 < t := by linarith
    have hpos : 0 < ‖(t : ℂ) ^ 2 + b‖ := (mul_pos hm (by positivity)).trans_le
      (hlocal b hb t ht.le)
    have hne := norm_pos_iff.mp hpos
    have hden : HasDerivAt (fun z : ℂ => (t : ℂ) ^ 2 + z) 1 b :=
      (hasDerivAt_id b).const_add ((t : ℂ) ^ 2)
    have hnum : HasDerivAt (fun _ : ℂ => (ρ t : ℂ)) 0 b := hasDerivAt_const b (ρ t : ℂ)
    simpa only [F, F', zero_mul, mul_one, zero_sub] using hnum.fun_div hden hne
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := F') (x₀ := a) (bound := fun t => (m ^ 2)⁻¹ * (ρ t / t ^ 2))
    (Metric.ball_mem_nhds a hδ) (Eventually.of_forall fun b => (hF_meas b).aestronglyMeasurable)
    hF_int (hF'_meas a).aestronglyMeasurable hbound (henv.const_mul (m ^ 2)⁻¹) hdiff
  exact h.2.differentiableAt

/-- Differentiation under the actual upper-branch integral. -/
theorem salmon_upperIntegral_differentiableAt {c : ℝ} (hc : 1 < c) {a : ℂ}
    (ha : a + (c : ℂ) ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (salmonUpperIntegral c) a := by
  have hρm : Measurable (salmonUpperDensity c) := by unfold salmonUpperDensity; fun_prop
  have hρ (t : ℝ) : 0 ≤ salmonUpperDensity c t := by unfold salmonUpperDensity; positivity
  exact weighted_stieltjes_differentiableAt hc.le ha hρm hρ (upperEnvelope_integrableOn hc)

set_option maxHeartbeats 800000 in
private lemma salmon_upperDerivative_differentiableAt {c : ℝ} (hc : 1 < c) {w : ℂ}
    (hw : w ^ 2 + (c : ℂ) ^ 2 ∈ Complex.slitPlane) :
    DifferentiableAt ℂ (salmonUpperDerivative c) w := by
  have hSquare : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) w := differentiableAt_id.pow 2
  have harg : DifferentiableAt ℂ (fun z : ℂ => z ^ 2 + (c : ℂ) ^ 2) w :=
    hSquare.add_const ((c : ℂ) ^ 2)
  have hsqrt := (Complex.differentiableAt_sqrt hw).comp w harg
  have hI := (salmon_upperIntegral_differentiableAt hc (a := w ^ 2) hw).comp w hSquare
  unfold salmonUpperDerivative
  exact (hsqrt.const_mul (2 / (Real.pi : ℂ))).fun_mul hI

private lemma salmon_upperStrip_differentiableOn {c : ℝ} (hc : 1 < c) :
    DifferentiableOn ℂ (fun lam : ℂ => salmonUpperDerivative c (Complex.sinh (2 * lam))) salmonUpperStrip := by
  intro lam hlam
  have hmul : DifferentiableAt ℂ (fun z : ℂ => 2 * z) lam :=
    differentiableAt_id.const_mul 2
  have hSinh : DifferentiableAt ℂ (fun z : ℂ => Complex.sinh (2 * z)) lam :=
    Complex.differentiableAt_sinh.comp lam hmul
  have hD := salmon_upperDerivative_differentiableAt hc (salmon_upper_square_add_mem_slitPlane hc hlam)
  exact (hD.comp lam hSinh).differentiableWithinAt

/-- The actual upper-branch formula `D(sinh(2λ))` is holomorphic on the full strip. -/
theorem salmon_upperStrip_analyticOnNhd {c : ℝ} (hc : 1 < c) :
    AnalyticOnNhd ℂ (fun lam : ℂ => salmonUpperDerivative c (Complex.sinh (2 * lam))) salmonUpperStrip := by
  have hopen : IsOpen salmonUpperStrip :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  exact (salmon_upperStrip_differentiableOn hc).analyticOnNhd hopen

/-- A continuous upper-branch derivative on positive real arguments takes the
specified right derivative of the potential at the endpoint. -/
theorem salmon_upper_zero_eq_right_derivative {c s : ℝ} (hc : 1 < c) {W : ℝ → ℝ}
    (hzero : HasDerivWithinAt W s (Ici 0) 0)
    (hpos : ∀ (σ : ℝ), 0 < σ → HasDerivAt W
      (salmonUpperDerivative c (Complex.sinh (2 * (σ : ℂ)))).re σ) :
    salmonUpperDerivative c 0 = (s : ℂ) := by
  let f (z : ℂ) := salmonUpperDerivative c (Complex.sinh (2 * z))
  have hzero_strip : (0 : ℂ) ∈ salmonUpperStrip := by
    simpa [salmonUpperStrip] using (show 0 < Real.pi / 4 by positivity)
  have hcf : ContinuousAt f 0 := (salmon_upperStrip_analyticOnNhd hc 0 hzero_strip).continuousAt
  have hc_real : ContinuousAt (fun x : ℝ => (f (x : ℂ)).re) 0 := by
    have hcf_re : ContinuousAt (fun z : ℂ => (f z).re) (0 : ℂ) :=
      Complex.continuous_re.continuousAt.comp' hcf
    have hof : ContinuousAt (fun x : ℝ => (x : ℂ)) (0 : ℝ) := Complex.continuous_ofReal.continuousAt
    have h : ContinuousAt (fun z : ℂ => (f z).re) (((0 : ℝ) : ℂ)) := by simpa using hcf_re
    exact h.comp' hof
  have hlim : Tendsto (fun x : ℝ => (f (x : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 (f 0).re) := by
    have h := hc_real.continuousWithinAt (s := Ioi (0 : ℝ))
    simpa only [ContinuousWithinAt, Complex.ofReal_zero] using h
  have hself : ∀ᶠ x in 𝓝[>] (0 : ℝ), x ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have heq : (fun x : ℝ => (f (x : ℂ)).re) =ᶠ[𝓝[>] (0 : ℝ)] fun x => deriv W x :=
    hself.mono fun x hx => (hpos x hx).deriv.symm
  have hW_diff : DifferentiableOn ℝ W (Ioi 0) := fun x hx =>
    (hpos x hx).differentiableAt.differentiableWithinAt
  have hW_cont : ContinuousWithinAt W (Ioi 0) 0 :=
    hzero.continuousWithinAt.mono Ioi_subset_Ici_self
  have hnew := hasDerivWithinAt_Ici_of_tendsto_deriv hW_diff hW_cont self_mem_nhdsWithin
    (hlim.congr' heq)
  have hre : (f 0).re = s := (hnew.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hzero.derivWithin (uniqueDiffWithinAt_Ici 0))
  apply Complex.ext
  · simpa [f] using hre
  · rw [← Complex.ofReal_zero, salmon_upperDerivative_ofReal]
    simp

/-- The full-strip bound follows from the positive half-strip bound and the even
 holomorphic extension, including points on the imaginary axis. -/
theorem salmon_upperStrip_norm_le_of_positive_half {c : ℝ} (hc : 1 < c)
    (hhalf : ∀ lam ∈ salmonUpperStrip, 0 < lam.re →
      ‖salmonUpperDerivative c (Complex.sinh (2 * lam))‖ ≤ 1) :
    ∀ lam ∈ salmonUpperStrip, ‖salmonUpperDerivative c (Complex.sinh (2 * lam))‖ ≤ 1 := by
  intro lam hlam
  rcases lt_trichotomy (0 : ℝ) lam.re with (hpos | hzero | hneg)
  · exact hhalf lam hlam hpos
  · let f (z : ℂ) := salmonUpperDerivative c (Complex.sinh (2 * z))
    have hcf : ContinuousAt f lam := (salmon_upperStrip_analyticOnNhd hc lam hlam).continuousAt
    have hcg : ContinuousAt (fun x : ℝ => (x : ℂ) + lam) 0 :=
      (Complex.continuous_ofReal.add continuous_const).continuousAt
    have hcf' : ContinuousAt (fun x : ℝ => ‖f ((x : ℂ) + lam)‖) 0 := by
      exact hcf.norm.comp_of_eq hcg (by simp)
    have hlim : Tendsto (fun x : ℝ => ‖f ((x : ℂ) + lam)‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖f lam‖) := by
      have h := hcf'.continuousWithinAt (s := Ioi (0 : ℝ))
      simpa only [ContinuousWithinAt, Complex.ofReal_zero, zero_add] using h
    apply le_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
    have hstrip : (x : ℂ) + lam ∈ salmonUpperStrip := by simpa [salmonUpperStrip, Complex.add_im] using hlam
    have hxre : 0 < ((x : ℂ) + lam).re := by
      simpa [Complex.add_re, ← hzero] using (show 0 < x from hx)
    exact hhalf _ hstrip hxre
  · have hstrip : -lam ∈ salmonUpperStrip := by simpa [salmonUpperStrip, Complex.neg_im] using hlam
    have h := hhalf (-lam) hstrip (by simpa [Complex.neg_re] using hneg)
    simpa only [mul_neg, Complex.sinh_neg, salmon_upperDerivative_even] using h

end InfoTheory.PaperProofs.BscReliabilityDelsarteLp

open Lean InfoTheory.PaperProofs.BscReliabilityDelsarteLp in
run_cmd do
  for decl in [``salmon_sinh_two_re_pos, ``salmon_sinh_two_abs_im_lt_of_re_zero,
      ``salmon_upper_square_add_mem_slitPlane,
      ``salmon_upper_denominator_ne_zero, ``salmon_upper_sqrt_of_real,
      ``salmon_upperDerivative_even, ``salmon_upperIntegral_eq_Ici, ``salmon_upperDerivative_ofReal,
      ``weighted_stieltjes_denominator_local, ``weighted_stieltjes_differentiableAt,
      ``salmon_upperIntegral_differentiableAt, ``salmon_upperStrip_analyticOnNhd,
      ``salmon_upper_zero_eq_right_derivative, ``salmon_upperStrip_norm_le_of_positive_half] do
    let axioms ← collectAxioms decl
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"
