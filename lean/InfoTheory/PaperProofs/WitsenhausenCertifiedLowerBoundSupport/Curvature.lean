import InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBoundSupport.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Curvature Bound on Binary Gaussian Risk (Lemma 5, Appendix A)

Formalization of **Lemma 5 (`lem:curv`)**:
For `a, b > 0` and all `t ≥ 0`, `F_{a,b}''(t) ≤ 6 √(a b)`, together with the resulting
second-order Taylor upper bound `F_{a,b}(s) ≤ F_{a,b}(t) + F_{a,b}'(t)(s - t) + 3 √(a b) (s - t)²`
for all `s, t ≥ 0`.
-/

noncomputable section

namespace InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound

open MeasureTheory Real Filter
open scoped Topology

/-- Integrand factor `g_z(t) = exp(-t² / 8) / cosh(t z / 2 + λ)` from Appendix A. -/
def gSech (lam z t : ℝ) : ℝ :=
  Real.exp (-t ^ 2 / 8) / Real.cosh (t * z / 2 + lam)

/-- First log-derivative `ℓ'(t) = -t / 4 - (z / 2) tanh(t z / 2 + λ)`. -/
def ellDeriv1 (lam z t : ℝ) : ℝ :=
  -t / 4 - (z / 2) * Real.tanh (t * z / 2 + lam)

/-- Second log-derivative `ℓ''(t) = -1 / 4 - (z² / 4) / cosh²(t z / 2 + λ)`. -/
def ellDeriv2 (lam z t : ℝ) : ℝ :=
  -1 / 4 - (z ^ 2 / 4) / (Real.cosh (t * z / 2 + lam)) ^ 2

/-- Integrand `h_z(t) = (t² / 2) g_z(t)`. -/
def hCurv (lam z t : ℝ) : ℝ :=
  (t ^ 2 / 2) * gSech lam z t

/-- First `t`-derivative of `h_z(t)`. -/
def hCurvD1 (lam z t : ℝ) : ℝ :=
  (t + (t ^ 2 / 2) * ellDeriv1 lam z t) * gSech lam z t

/-- Second `t`-derivative of `h_z(t)`. -/
def hCurvD2 (lam z t : ℝ) : ℝ :=
  (1 + 2 * t * ellDeriv1 lam z t +
    (t ^ 2 / 2) * (ellDeriv2 lam z t + (ellDeriv1 lam z t) ^ 2)) * gSech lam z t

lemma gSech_pos (lam z t : ℝ) : 0 < gSech lam z t :=
  div_pos (Real.exp_pos _) (Real.cosh_pos _)

lemma gSech_le_exp (lam z t : ℝ) : gSech lam z t ≤ Real.exp (-t ^ 2 / 8) :=
  div_le_self (Real.exp_nonneg _) (Real.one_le_cosh _)

lemma gSech_le_one (lam z t : ℝ) : gSech lam z t ≤ 1 :=
  (gSech_le_exp lam z t).trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t]))

lemma abs_tanh_le_one (x : ℝ) : |Real.tanh x| ≤ 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x),
    div_le_one (Real.cosh_pos x)]
  rw [abs_le]
  constructor
  · rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos x, Real.exp_pos (-x)]
  · rw [Real.sinh_eq, Real.cosh_eq]; linarith [Real.exp_pos x, Real.exp_pos (-x)]

lemma hasDerivAt_gSech (lam z t : ℝ) :
    HasDerivAt (gSech lam z) (gSech lam z t * ellDeriv1 lam z t) t := by
  unfold gSech ellDeriv1
  have h1 : HasDerivAt (fun x => Real.exp (-x ^ 2 / 8))
      (Real.exp (-t ^ 2 / 8) * (-t / 4)) t := by
    have ha : HasDerivAt (fun x => -x ^ 2 / 8) (-t / 4) t := by
      convert ((hasDerivAt_pow 2 t).neg).div_const 8 using 1; ring
    exact ha.exp
  have h2 : HasDerivAt (fun x => Real.cosh (x * z / 2 + lam))
      (Real.sinh (t * z / 2 + lam) * (z / 2)) t := by
    have ha : HasDerivAt (fun x => x * z / 2 + lam) (z / 2) t := by
      have h := (((hasDerivAt_id t).mul_const z).div_const 2).add_const lam
      simpa [one_mul] using h
    exact (Real.hasDerivAt_cosh _).comp t ha
  convert h1.div h2 (Real.cosh_pos _).ne' using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh (t * z / 2 + lam) ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

lemma hasDerivAt_ellDeriv1 (lam z t : ℝ) :
    HasDerivAt (ellDeriv1 lam z) (ellDeriv2 lam z t) t := by
  unfold ellDeriv1 ellDeriv2
  have h1 : HasDerivAt (fun x => -x / 4) (-1 / 4) t := by
    simpa using (hasDerivAt_id t).neg.div_const 4
  have h2 : HasDerivAt (fun x => Real.tanh (x * z / 2 + lam))
      (((Real.cosh (t * z / 2 + lam)) ^ 2)⁻¹ * (z / 2)) t := by
    have ha : HasDerivAt (fun x => x * z / 2 + lam) (z / 2) t := by
      have h := (((hasDerivAt_id t).mul_const z).div_const 2).add_const lam
      simpa [one_mul] using h
    have ht : HasDerivAt Real.tanh ((Real.cosh (t * z / 2 + lam)) ^ 2)⁻¹ (t * z / 2 + lam) := by
      have hteq : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
      rw [hteq]
      have hd := (Real.hasDerivAt_sinh (t * z / 2 + lam)).div
        (Real.hasDerivAt_cosh (t * z / 2 + lam)) (Real.cosh_pos _).ne'
      convert hd using 1
      rw [← sq, ← sq, Real.cosh_sq_sub_sinh_sq, one_div]
    exact ht.comp t ha
  convert h1.sub (h2.const_mul (z / 2)) using 1
  ring

lemma hasDerivAt_hCurv (lam z t : ℝ) :
    HasDerivAt (hCurv lam z) (hCurvD1 lam z t) t := by
  unfold hCurv hCurvD1
  have h1 : HasDerivAt (fun x => x ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
  convert h1.mul (hasDerivAt_gSech lam z t) using 1
  ring

lemma hasDerivAt_hCurvD1 (lam z t : ℝ) :
    HasDerivAt (hCurvD1 lam z) (hCurvD2 lam z t) t := by
  unfold hCurvD1 hCurvD2
  have h1 : HasDerivAt (fun x => x + (x ^ 2 / 2) * ellDeriv1 lam z x)
      (1 + t * ellDeriv1 lam z t + (t ^ 2 / 2) * ellDeriv2 lam z t) t := by
    have hsq : HasDerivAt (fun x => x ^ 2 / 2) t t := by
      convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hm : HasDerivAt (fun x => x + (x ^ 2 / 2) * ellDeriv1 lam z x)
        (1 + (t * ellDeriv1 lam z t + (t ^ 2 / 2) * ellDeriv2 lam z t)) t :=
      (hasDerivAt_id t).add (hsq.mul (hasDerivAt_ellDeriv1 lam z t))
    convert hm using 1
    ring
  convert h1.mul (hasDerivAt_gSech lam z t) using 1
  ring

lemma abs_ellDeriv1_le (lam z t : ℝ) :
    |ellDeriv1 lam z t| ≤ |t| / 4 + |z| / 2 := by
  unfold ellDeriv1
  calc |-t / 4 - z / 2 * Real.tanh (t * z / 2 + lam)|
      ≤ |-t / 4| + |z / 2 * Real.tanh (t * z / 2 + lam)| := abs_sub _ _
    _ = |t| / 4 + (|z| / 2) * |Real.tanh (t * z / 2 + lam)| := by
        rw [abs_div, abs_neg, abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ |t| / 4 + (|z| / 2) * 1 := by
        gcongr; exact abs_tanh_le_one _
    _ = |t| / 4 + |z| / 2 := by ring

lemma abs_ellDeriv2_le (lam z t : ℝ) :
    |ellDeriv2 lam z t| ≤ 1 / 4 + z ^ 2 / 4 := by
  unfold ellDeriv2
  have h1 : (Real.cosh (t * z / 2 + lam)) ^ 2 ≥ 1 := by
    nlinarith [Real.one_le_cosh (t * z / 2 + lam)]
  have h2 : (z ^ 2 / 4) / (Real.cosh (t * z / 2 + lam)) ^ 2 ≤ z ^ 2 / 4 :=
    div_le_self (by positivity) h1
  have h3 : 0 ≤ (z ^ 2 / 4) / (Real.cosh (t * z / 2 + lam)) ^ 2 := by positivity
  rw [abs_le]
  constructor <;> linarith

lemma abs_hCurvD1_le (lam z t : ℝ) :
    |hCurvD1 lam z t| ≤ |t| + t ^ 2 / 2 * (|t| / 4 + |z| / 2) := by
  unfold hCurvD1
  rw [abs_mul, abs_of_pos (gSech_pos lam z t)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (gSech_le_one lam z t)).trans ?_
  calc |t + t ^ 2 / 2 * ellDeriv1 lam z t|
      ≤ |t| + |t ^ 2 / 2 * ellDeriv1 lam z t| := abs_add_le _ _
    _ = |t| + t ^ 2 / 2 * |ellDeriv1 lam z t| := by
        rw [abs_mul, abs_of_nonneg (show 0 ≤ t ^ 2 / 2 by positivity)]
    _ ≤ |t| + t ^ 2 / 2 * (|t| / 4 + |z| / 2) := by
        gcongr; exact abs_ellDeriv1_le lam z t

lemma abs_hCurvD2_le (lam z t : ℝ) :
    |hCurvD2 lam z t| ≤ 1 + 2 * |t| * (|t| / 4 + |z| / 2) +
      t ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (|t| / 4 + |z| / 2) ^ 2) := by
  unfold hCurvD2
  rw [abs_mul, abs_of_pos (gSech_pos lam z t)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (gSech_le_one lam z t)).trans ?_
  have h1 := abs_ellDeriv1_le lam z t
  have h2 := abs_ellDeriv2_le lam z t
  have h3 : (ellDeriv1 lam z t) ^ 2 ≤ (|t| / 4 + |z| / 2) ^ 2 := by
    rw [← sq_abs (ellDeriv1 lam z t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  calc |1 + 2 * t * ellDeriv1 lam z t + t ^ 2 / 2 * (ellDeriv2 lam z t + ellDeriv1 lam z t ^ 2)|
      ≤ |1 + 2 * t * ellDeriv1 lam z t| + |t ^ 2 / 2 * (ellDeriv2 lam z t + ellDeriv1 lam z t ^ 2)| :=
        abs_add_le _ _
    _ ≤ (|1| + |2 * t * ellDeriv1 lam z t|) +
        t ^ 2 / 2 * (|ellDeriv2 lam z t| + |ellDeriv1 lam z t ^ 2|) := by
        gcongr
        · exact abs_add_le _ _
        · rw [abs_mul, abs_of_nonneg (by positivity)]
          exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity)
    _ ≤ 1 + 2 * |t| * (|t| / 4 + |z| / 2) +
        t ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (|t| / 4 + |z| / 2) ^ 2) := by
        rw [abs_one, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (sq_nonneg (ellDeriv1 lam z t))]
        gcongr

lemma integrable_poly_phi (c₀ c₁ c₂ : ℝ) :
    Integrable (fun z : ℝ => phi z * (c₀ + c₁ * |z| + c₂ * z ^ 2)) := by
  have heq : (fun z : ℝ => phi z * (c₀ + c₁ * |z| + c₂ * z ^ 2)) =
      fun z => c₀ * phi z + c₁ * (|z| * phi z) + c₂ * (z ^ 2 * phi z) := by
    ext z; ring
  rw [heq]
  exact ((integrable_phi.const_mul c₀).add (integrable_abs_mul_phi.const_mul c₁)).add
    (integrable_sq_mul_phi.const_mul c₂)

lemma integrable_phi_mul_hCurv (lam t : ℝ) :
    Integrable (fun z : ℝ => phi z * hCurv lam z t) := by
  have hcont : Continuous (fun z : ℝ => phi z * hCurv lam z t) := by
    unfold hCurv gSech
    refine continuous_phi.mul (continuous_const.mul (continuous_const.div ?_ (fun z => (Real.cosh_pos _).ne')))
    exact Real.continuous_cosh.comp ((continuous_const.mul continuous_id |>.div_const 2).add continuous_const)
  refine (integrable_phi.const_mul (t ^ 2 / 2)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with z
  unfold hCurv
  rw [Real.norm_of_nonneg (mul_nonneg (phi_nonneg z) (mul_nonneg (by positivity) (gSech_pos lam z t).le))]
  have hnn : 0 ≤ phi z * (t ^ 2 / 2) := mul_nonneg (phi_nonneg z) (by positivity)
  calc phi z * (t ^ 2 / 2 * gSech lam z t)
      = (phi z * (t ^ 2 / 2)) * gSech lam z t := by ring
    _ ≤ (phi z * (t ^ 2 / 2)) * 1 := mul_le_mul_of_nonneg_left (gSech_le_one lam z t) hnn
    _ = t ^ 2 / 2 * phi z := by ring

lemma integrable_phi_mul_hCurvD1 (lam t : ℝ) :
    Integrable (fun z : ℝ => phi z * hCurvD1 lam z t) := by
  have hcont : Continuous (fun z : ℝ => phi z * hCurvD1 lam z t) := by
    unfold hCurvD1 ellDeriv1 gSech
    refine continuous_phi.mul ?_
    refine Continuous.mul ?_ ?_
    · refine continuous_const.add (continuous_const.mul (continuous_const.sub ?_))
      refine (continuous_id.div_const 2).mul ?_
      have htanh : Continuous (fun z => Real.tanh (t * z / 2 + lam)) := by
        simp_rw [Real.tanh_eq_sinh_div_cosh]
        exact (Real.continuous_sinh.comp ((continuous_const.mul continuous_id |>.div_const 2).add continuous_const)).div
          (Real.continuous_cosh.comp ((continuous_const.mul continuous_id |>.div_const 2).add continuous_const))
          (fun z => (Real.cosh_pos _).ne')
      exact htanh
    · exact continuous_const.div
        (Real.continuous_cosh.comp ((continuous_const.mul continuous_id |>.div_const 2).add continuous_const))
        (fun z => (Real.cosh_pos _).ne')
  refine (integrable_poly_phi (|t| + t ^ 2 * |t| / 8) (t ^ 2 / 4) 0).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg z)]
  have := abs_hCurvD1_le lam z t
  nlinarith [phi_nonneg z]

lemma integrable_phi_mul_hCurvD2 (lam t : ℝ) :
    Integrable (fun z : ℝ => phi z * hCurvD2 lam z t) := by
  have hcont : Continuous (fun z : ℝ => phi z * hCurvD2 lam z t) := by
    unfold hCurvD2 ellDeriv1 ellDeriv2 gSech
    have harg : Continuous (fun z : ℝ => t * z / 2 + lam) :=
      (continuous_const.mul continuous_id |>.div_const 2).add continuous_const
    have hch : Continuous (fun z : ℝ => Real.cosh (t * z / 2 + lam)) := Real.continuous_cosh.comp harg
    have hth : Continuous (fun z : ℝ => Real.tanh (t * z / 2 + lam)) := by
      simp_rw [Real.tanh_eq_sinh_div_cosh]
      exact (Real.continuous_sinh.comp harg).div hch (fun z => (Real.cosh_pos _).ne')
    have hd1 : Continuous (fun z : ℝ => -t / 4 - z / 2 * Real.tanh (t * z / 2 + lam)) :=
      continuous_const.sub ((continuous_id.div_const 2).mul hth)
    have hd2 : Continuous (fun z : ℝ => -1 / 4 - z ^ 2 / 4 / Real.cosh (t * z / 2 + lam) ^ 2) :=
      continuous_const.sub (((continuous_pow 2).div_const 4).div (hch.pow 2) (fun z => pow_ne_zero 2 (Real.cosh_pos _).ne'))
    exact continuous_phi.mul (((continuous_const.add (continuous_const.mul hd1)).add
      (continuous_const.mul (hd2.add (hd1.pow 2)))).mul
      (continuous_const.div hch (fun z => (Real.cosh_pos _).ne')))
  set R := |t|
  refine (integrable_poly_phi (1 + R ^ 2 + R ^ 4) (R + R ^ 3) (R ^ 2)).mono'
    hcont.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg z)]
  have h1 := abs_hCurvD2_le lam z t
  have hR : t ^ 2 = R ^ 2 := (sq_abs t).symm
  rw [hR] at h1
  have hpoly : 1 + 2 * R * (R / 4 + |z| / 2) +
      R ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (R / 4 + |z| / 2) ^ 2) ≤
      1 + R ^ 2 + R ^ 4 + (R + R ^ 3) * |z| + R ^ 2 * z ^ 2 := by
    have hsqz : |z| ^ 2 = z ^ 2 := sq_abs z
    have hRnn : 0 ≤ R := abs_nonneg t
    have hdiff : (1 + R ^ 2 + R ^ 4 + (R + R ^ 3) * |z| + R ^ 2 * z ^ 2) -
        (1 + 2 * R * (R / 4 + |z| / 2) + R ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (R / 4 + |z| / 2) ^ 2)) =
        (3 / 8) * R ^ 2 + (31 / 32) * R ^ 4 + (7 / 8) * R ^ 3 * |z| + (3 / 4) * R ^ 2 * z ^ 2 := by
      nlinarith [hsqz]
    have hpos : 0 ≤ (3 / 8) * R ^ 2 + (31 / 32) * R ^ 4 + (7 / 8) * R ^ 3 * |z| + (3 / 4) * R ^ 2 * z ^ 2 := by
      positivity
    linarith
  nlinarith [phi_nonneg z]

lemma hasDerivAt_integral_hCurv (lam t₀ : ℝ) :
    HasDerivAt (fun t => ∫ z : ℝ, phi z * hCurv lam z t)
      (∫ z : ℝ, phi z * hCurvD1 lam z t₀) t₀ := by
  set R := |t₀| + 1
  have hR : 0 ≤ R := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (F := fun t z => phi z * hCurv lam z t)
    (F' := fun t z => phi z * hCurvD1 lam z t)
    (bound := fun z => phi z * ((R + R ^ 3 / 8) + (R ^ 2 / 4) * |z| + 0 * z ^ 2))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun t => (integrable_phi_mul_hCurv lam t).aestronglyMeasurable
  · exact integrable_phi_mul_hCurv lam t₀
  · exact (integrable_phi_mul_hCurvD1 lam t₀).aestronglyMeasurable
  · filter_upwards with z t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg z)]
    have hle : |t| ≤ R := by
      have := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    have h1 := abs_hCurvD1_le lam z t
    have hsq : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hle 2
    have h3 : t ^ 2 * |t| ≤ R ^ 3 := by
      calc t ^ 2 * |t| ≤ R ^ 2 * R := mul_le_mul hsq hle (abs_nonneg t) (sq_nonneg R)
        _ = R ^ 3 := by ring
    have hbound : |t| + t ^ 2 / 2 * (|t| / 4 + |z| / 2) ≤
        (R + R ^ 3 / 8) + R ^ 2 / 4 * |z| + 0 * z ^ 2 := by
      nlinarith [abs_nonneg z]
    exact mul_le_mul_of_nonneg_left (h1.trans hbound) (phi_nonneg z)
  · exact integrable_poly_phi (R + R ^ 3 / 8) (R ^ 2 / 4) 0
  · filter_upwards with z t _
    exact (hasDerivAt_hCurv lam z t).const_mul (phi z)

lemma hasDerivAt_integral_hCurvD1 (lam t₀ : ℝ) :
    HasDerivAt (fun t => ∫ z : ℝ, phi z * hCurvD1 lam z t)
      (∫ z : ℝ, phi z * hCurvD2 lam z t₀) t₀ := by
  set R := |t₀| + 1
  have hR : 0 ≤ R := by positivity
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball t₀ 1) (Metric.ball_mem_nhds t₀ zero_lt_one)
    (F := fun t z => phi z * hCurvD1 lam z t)
    (F' := fun t z => phi z * hCurvD2 lam z t)
    (bound := fun z => phi z * ((1 + R ^ 2 + R ^ 4) + (R + R ^ 3) * |z| + R ^ 2 * z ^ 2))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Filter.Eventually.of_forall fun t => (integrable_phi_mul_hCurvD1 lam t).aestronglyMeasurable
  · exact integrable_phi_mul_hCurvD1 lam t₀
  · exact (integrable_phi_mul_hCurvD2 lam t₀).aestronglyMeasurable
  · filter_upwards with z t ht
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (phi_nonneg z)]
    have hle : |t| ≤ R := by
      have := Metric.mem_ball.mp ht
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub t t₀
      linarith
    have h1 := abs_hCurvD2_le lam z t
    have hsq : t ^ 2 ≤ R ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) hle 2
    have h3 : t ^ 2 * |t| ≤ R ^ 3 := by
      calc t ^ 2 * |t| ≤ R ^ 2 * R := mul_le_mul hsq hle (abs_nonneg t) (sq_nonneg R)
        _ = R ^ 3 := by ring
    have h4 : t ^ 4 ≤ R ^ 4 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ ≤ (R ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg t) hsq 2
        _ = R ^ 4 := by ring
    have hsqz : |z| ^ 2 = z ^ 2 := sq_abs z
    have hbound : 1 + 2 * |t| * (|t| / 4 + |z| / 2) +
        t ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (|t| / 4 + |z| / 2) ^ 2) ≤
        1 + R ^ 2 + R ^ 4 + (R + R ^ 3) * |z| + R ^ 2 * z ^ 2 := by
      have hsqt : |t| ^ 2 = t ^ 2 := sq_abs t
      have hstep1 : 1 + 2 * |t| * (|t| / 4 + |z| / 2) +
          t ^ 2 / 2 * (1 / 4 + z ^ 2 / 4 + (|t| / 4 + |z| / 2) ^ 2) =
          1 + (5 / 8) * t ^ 2 + (1 / 32) * t ^ 4 + (|t| + (1 / 8) * (t ^ 2 * |t|)) * |z| + (1 / 4) * t ^ 2 * z ^ 2 := by
        nlinarith [hsqt, hsqz]
      rw [hstep1]
      have hza : (|t| + 1 / 8 * (t ^ 2 * |t|)) * |z| ≤ (R + R ^ 3) * |z| :=
        mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg t, sq_nonneg t, sq_nonneg R]) (abs_nonneg z)
      have hzb : 1 / 4 * t ^ 2 * z ^ 2 ≤ R ^ 2 * z ^ 2 :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg t, sq_nonneg R]) (sq_nonneg z)
      nlinarith [sq_nonneg t, sq_nonneg R]
    exact mul_le_mul_of_nonneg_left (h1.trans hbound) (phi_nonneg z)
  · exact integrable_poly_phi (1 + R ^ 2 + R ^ 4) (R + R ^ 3) (R ^ 2)
  · filter_upwards with z t _
    exact (hasDerivAt_hCurvD1 lam z t).const_mul (phi z)

lemma hasDerivAt_F_bin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (F_bin a b)
      (Real.sqrt (a * b) * ∫ z : ℝ, phi z * hCurvD1 (Real.log (b / a) / 2) z t) t := by
  have heq : F_bin a b = fun x =>
      Real.sqrt (a * b) * ∫ z : ℝ, phi z * hCurv (Real.log (b / a) / 2) z x := by
    ext x
    rw [F_bin_eq_sech ha hb x]
    unfold hCurv gSech
    have h1 : (fun z => phi z * (x ^ 2 / 2 * (Real.exp (-x ^ 2 / 8) /
        Real.cosh (x * z / 2 + Real.log (b / a) / 2)))) =
        fun z => (x ^ 2 / 2 * Real.exp (-x ^ 2 / 8)) *
          (phi z / Real.cosh (x * z / 2 + Real.log (b / a) / 2)) := by
      ext z; ring
    rw [h1, integral_const_mul]
    ring
  rw [heq]
  exact (hasDerivAt_integral_hCurv (Real.log (b / a) / 2) t).const_mul _

lemma hasDerivAt_deriv_F_bin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    HasDerivAt (deriv (F_bin a b))
      (Real.sqrt (a * b) * ∫ z : ℝ, phi z * hCurvD2 (Real.log (b / a) / 2) z t) t := by
  have heq : deriv (F_bin a b) = fun x =>
      Real.sqrt (a * b) * ∫ z : ℝ, phi z * hCurvD1 (Real.log (b / a) / 2) z x := by
    ext x
    exact (hasDerivAt_F_bin ha hb x).deriv
  rw [heq]
  exact (hasDerivAt_integral_hCurvD1 (Real.log (b / a) / 2) t).const_mul _

lemma hCurvD2_le_poly {lam z t : ℝ} (ht : 0 ≤ t) :
    hCurvD2 lam z t ≤ Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4) := by
  unfold hCurvD2
  have hg_pos : 0 < gSech lam z t := gSech_pos lam z t
  have h1 : ellDeriv1 lam z t ≤ |z| / 2 := by
    unfold ellDeriv1
    have hth : |z / 2 * Real.tanh (t * z / 2 + lam)| ≤ |z| / 2 := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact mul_le_of_le_one_right (by positivity) (abs_tanh_le_one _)
    have hle := neg_abs_le (z / 2 * Real.tanh (t * z / 2 + lam))
    linarith
  have h2 : ellDeriv2 lam z t ≤ 0 := by
    unfold ellDeriv2
    have : 0 ≤ (z ^ 2 / 4) / (Real.cosh (t * z / 2 + lam)) ^ 2 := by positivity
    linarith
  have h3 : (ellDeriv1 lam z t) ^ 2 ≤ t ^ 2 / 8 + z ^ 2 / 2 := by
    have habs := abs_ellDeriv1_le lam z t
    rw [abs_of_nonneg ht] at habs
    have hsq : (ellDeriv1 lam z t) ^ 2 ≤ (t / 4 + |z| / 2) ^ 2 := by
      rw [← sq_abs (ellDeriv1 lam z t)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    have hsqz : |z| ^ 2 = z ^ 2 := sq_abs z
    nlinarith [sq_nonneg (t / 4 - |z| / 2), hsqz]
  have hfactor : 1 + 2 * t * ellDeriv1 lam z t +
      t ^ 2 / 2 * (ellDeriv2 lam z t + ellDeriv1 lam z t ^ 2) ≤
      1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4 := by
    nlinarith [sq_nonneg t]
  have hrhs_nn : 0 ≤ 1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4 := by positivity
  calc (1 + 2 * t * ellDeriv1 lam z t +
        t ^ 2 / 2 * (ellDeriv2 lam z t + ellDeriv1 lam z t ^ 2)) * gSech lam z t
      ≤ (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4) * gSech lam z t :=
        mul_le_mul_of_nonneg_right hfactor hg_pos.le
    _ ≤ (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4) * Real.exp (-t ^ 2 / 8) :=
        mul_le_mul_of_nonneg_left (gSech_le_exp lam z t) hrhs_nn
    _ = Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4) := mul_comm _ _

lemma exp_neg_sq_div_eight_poly_le_six {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t ^ 2 / 8) * (1 + t + t ^ 4 / 16 + t ^ 2 / 4) ≤ 6 := by
  set u := t ^ 2 / 8
  have hu : 0 ≤ u := by positivity
  have hexp : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 ≤ Real.exp u := by
    have h := Real.sum_le_exp_of_nonneg hu 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat] at h
    have h3 : (3 : ℕ).factorial = 6 := by norm_num
    rw [h3] at h
    push_cast at h
    linarith
  have htu : t ≤ 1 + 2 * u := by
    have : (t - 2) ^ 2 ≥ 0 := sq_nonneg _
    dsimp only [u]; linarith
  have hpoly : 1 + t + t ^ 4 / 16 + t ^ 2 / 4 ≤ 6 * (1 + u + u ^ 2 / 2 + u ^ 3 / 6) := by
    have h4 : t ^ 4 / 16 = 4 * u ^ 2 := by dsimp only [u]; ring
    have h2 : t ^ 2 / 4 = 2 * u := by dsimp only [u]; ring
    rw [h4, h2]
    nlinarith [sq_nonneg (u - 1 / 2)]
  have heq : Real.exp (-t ^ 2 / 8) = (Real.exp u)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; dsimp only [u]; ring
  rw [heq, inv_mul_le_iff₀ (Real.exp_pos u)]
  linarith

/-- **Lemma 5 (`lem:curv`)**: For `a, b > 0` and all `t ≥ 0`, `F_{a,b}''(t) ≤ 6 √(a b)`. -/
theorem F_bin_second_deriv_le {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t) :
    deriv (deriv (F_bin a b)) t ≤ 6 * Real.sqrt (a * b) := by
  rw [(hasDerivAt_deriv_F_bin ha hb t).deriv]
  set lam := Real.log (b / a) / 2
  have hint_rhs : Integrable (fun z : ℝ =>
      phi z * (Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4))) := by
    have heq : (fun z : ℝ =>
        phi z * (Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4))) =
        fun z => Real.exp (-t ^ 2 / 8) *
          (phi z * ((1 + t ^ 4 / 16) + t * |z| + (t ^ 2 / 4) * z ^ 2)) := by
      ext z; ring
    rw [heq]
    exact (integrable_poly_phi (1 + t ^ 4 / 16) t (t ^ 2 / 4)).const_mul _
  have hint_le : ∫ z : ℝ, phi z * hCurvD2 lam z t ≤
      ∫ z : ℝ, phi z * (Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4)) :=
    integral_mono (integrable_phi_mul_hCurvD2 lam t) hint_rhs fun z =>
      mul_le_mul_of_nonneg_left (hCurvD2_le_poly ht) (phi_nonneg z)
  have hint_val : ∫ z : ℝ, phi z * (Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4)) ≤
      Real.exp (-t ^ 2 / 8) * (1 + t + t ^ 4 / 16 + t ^ 2 / 4) := by
    have heq : (fun z : ℝ =>
        phi z * (Real.exp (-t ^ 2 / 8) * (1 + t * |z| + t ^ 4 / 16 + t ^ 2 * z ^ 2 / 4))) =
        fun z => Real.exp (-t ^ 2 / 8) *
          ((1 + t ^ 4 / 16) * phi z + t * (|z| * phi z) + (t ^ 2 / 4) * (z ^ 2 * phi z)) := by
      ext z; ring
    rw [heq, integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hsplit : ∫ z : ℝ, ((1 + t ^ 4 / 16) * phi z + t * (|z| * phi z) + (t ^ 2 / 4) * (z ^ 2 * phi z)) =
        (1 + t ^ 4 / 16) * (∫ z : ℝ, phi z) + t * (∫ z : ℝ, |z| * phi z) +
          (t ^ 2 / 4) * (∫ z : ℝ, z ^ 2 * phi z) := by
      have ha1 := integrable_phi.const_mul (1 + t ^ 4 / 16)
      have ha2 := integrable_abs_mul_phi.const_mul t
      have ha3 := integrable_sq_mul_phi.const_mul (t ^ 2 / 4)
      have h12 := integral_add ha1 ha2
      have h123 := integral_add (ha1.add ha2) ha3
      rw [integral_const_mul, integral_const_mul] at h12
      rw [integral_const_mul] at h123
      exact h123.trans (congrArg (· + t ^ 2 / 4 * ∫ z : ℝ, z ^ 2 * phi z) h12)
    rw [hsplit, integral_phi, integral_sq_mul_phi]
    nlinarith [integral_abs_mul_phi_le_one]
  have h6 : ∫ z : ℝ, phi z * hCurvD2 lam z t ≤ 6 :=
    (hint_le.trans hint_val).trans (exp_neg_sq_div_eight_poly_le_six ht)
  have := mul_le_mul_of_nonneg_left h6 (Real.sqrt_nonneg (a * b))
  linarith

/-- Second-order Taylor upper bound from Lemma 5: for `a, b > 0` and `s, t ≥ 0`,
`F_{a,b}(s) ≤ F_{a,b}(t) + F_{a,b}'(t) (s - t) + 3 √(a b) (s - t)²`. -/
theorem F_bin_taylor_upper {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    F_bin a b s ≤ F_bin a b t + deriv (F_bin a b) t * (s - t) +
      3 * Real.sqrt (a * b) * (s - t) ^ 2 := by
  set C := Real.sqrt (a * b)
  let g : ℝ → ℝ := fun x =>
    F_bin a b x - F_bin a b t - deriv (F_bin a b) t * (x - t) - 3 * C * (x - t) ^ 2
  let g' : ℝ → ℝ := fun x =>
    deriv (F_bin a b) x - deriv (F_bin a b) t - 6 * C * (x - t)
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x => by
    have hF := (hasDerivAt_F_bin ha hb x)
    have hFd : HasDerivAt (F_bin a b) (deriv (F_bin a b) x) x := by
      rwa [hF.deriv]
    have hlin : HasDerivAt (fun y => deriv (F_bin a b) t * (y - t)) (deriv (F_bin a b) t) x := by
      simpa using ((hasDerivAt_id x).sub_const t).const_mul (deriv (F_bin a b) t)
    have hsq : HasDerivAt (fun y => 3 * C * (y - t) ^ 2) (6 * C * (x - t)) x := by
      have h1 : HasDerivAt (fun y => (y - t) ^ 2) (2 * (x - t)) x := by
        simpa [Function.comp_def] using (hasDerivAt_pow 2 (x - t)).comp x ((hasDerivAt_id x).sub_const t)
      convert h1.const_mul (3 * C) using 1; ring
    exact ((hFd.sub_const _).sub hlin).sub hsq
  have hg'_deriv : ∀ x, HasDerivAt g' (deriv (deriv (F_bin a b)) x - 6 * C) x := fun x => by
    have hF2 := hasDerivAt_deriv_F_bin ha hb x
    have hF2d : HasDerivAt (deriv (F_bin a b)) (deriv (deriv (F_bin a b)) x) x := by
      rwa [hF2.deriv]
    have hlin : HasDerivAt (fun y => 6 * C * (y - t)) (6 * C) x := by
      simpa using ((hasDerivAt_id x).sub_const t).const_mul (6 * C)
    exact (hF2d.sub_const _).sub hlin
  have hg'_anti : AntitoneOn g' (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_iff_continuousAt.mpr fun x => (hg'_deriv x).continuousAt).continuousOn
    · intro x _; exact (hg'_deriv x).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx0 : 0 ≤ x := interior_subset hx
      rw [(hg'_deriv x).deriv]
      linarith [F_bin_second_deriv_le ha hb hx0]
  have hgt : g t = 0 := by simp [g]
  have hg't : g' t = 0 := by simp [g']
  have hgs : g s ≤ 0 := by
    rcases le_total t s with hts | hst
    · -- On [t, s], g' x ≤ g' t = 0, so g is antitone on [t, s]
      have hanti : AntitoneOn g (Set.Icc t s) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc t s) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · intro x _; exact (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hg_deriv x).deriv, ← hg't]
          exact hg'_anti ht (ht.trans hx'.1) hx'.1
      rw [← hgt]
      exact hanti ⟨le_rfl, hts⟩ ⟨hts, le_rfl⟩ hts
    · -- On [s, t], g' x ≥ g' t = 0, so g is monotone on [s, t]
      have hmono : MonotoneOn g (Set.Icc s t) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s t) ?_ ?_ ?_
        · exact (continuous_iff_continuousAt.mpr fun x => (hg_deriv x).continuousAt).continuousOn
        · intro x _; exact (hg_deriv x).differentiableAt.differentiableWithinAt
        · intro x hx
          have hx' := interior_subset hx
          rw [(hg_deriv x).deriv, ← hg't]
          exact hg'_anti (hs.trans hx'.1) ht hx'.2
      rw [← hgt]
      exact hmono ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst
  dsimp only [g, C] at hgs
  linarith

end InfoTheory.PaperProofs.WitsenhausenCertifiedLowerBound
