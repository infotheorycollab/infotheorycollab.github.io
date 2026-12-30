import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseKernel
import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.RectIntegral

/-!
# Shifting the contour by one period of `tanh(w/2)`

The rectangle `[-L, L] × [0, 2π]` contains the single pole `iπ` of `tanh(w/2)/2`, with residue one.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory Complex
open scoped ENNReal Interval

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- Cauchy's formula on the rectangle for a function holomorphic near it. -/
lemma RI_pole_on {L H : ℝ} {a : ℂ} (h1 : |a.re| < L) (h2 : 0 < a.im) (h3 : a.im < H) {g : ℂ → ℂ}
    {U : Set ℂ} (hU : IsOpen U) (hR : Rc L H ⊆ U) (hg : DifferentiableOn ℂ g U) :
    RI L H (fun w => g w * (w - a)⁻¹) = 2 * Real.pi * I * g a := by
  have hL : 0 ≤ L := (abs_nonneg _).trans h1.le
  have hH : 0 ≤ H := (h2.trans h3).le
  have ha : a ∈ U := hR ⟨h1.le, h2.le, h3.le⟩
  have hd : DifferentiableOn ℂ (dslope g a) U := (differentiableOn_dslope (hU.mem_nhds ha)).mpr hg
  have e : ∀ w ∈ Rb L H, g w * (w - a)⁻¹ = g a * (w - a)⁻¹ + dslope g a w := fun w hw => by
    have hne := ne_of_interior h1 h2 h3 hw
    rw [dslope_of_ne _ (sub_ne_zero.mp hne), slope_def_field]
    field_simp; ring
  rw [RI_congr hL hH e, RI_add hL hH ?_ ((hd.mono hR).continuousOn.mono fun w hw => hw.1),
    RI_const_mul, RI_inv h1 h2 h3, RI_zero hL hH (hd.mono hR)]
  · ring
  · exact continuousOn_const.mul (ContinuousOn.inv₀ (by fun_prop)
      fun w hw => ne_of_interior h1 h2 h3 hw)

/-- The integrand on the shifted line. -/
noncomputable def tgs (x : ℝ) (w : ℂ) : ℂ :=
  Complex.tanh (w / 2) / 2 * cexp (-(w - x * I) ^ 2 / 2)

lemma cosh_half_zero {w : ℂ} (h : Complex.cosh (w / 2) = 0) (h0 : 0 ≤ w.im)
    (h1 : w.im ≤ 2 * Real.pi) : w = Real.pi * I := by
  rw [← Complex.cos_mul_I, Complex.cos_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hw : w = -((2 * k + 1) * Real.pi) * I := by
    have : w * (I * I) = (2 * k + 1) * Real.pi * I := by linear_combination 2 * I * hk
    rw [I_mul_I] at this; linear_combination -this
  have him : w.im = -((2 * k + 1) * Real.pi) := by
    rw [hw]; simp
  have hp := Real.pi_pos
  have k1 : (k : ℝ) < 0 := by
    by_contra hc
    push Not at hc
    nlinarith [mul_nonneg hc hp.le]
  have k2 : (-2 : ℝ) < k := by
    by_contra hc
    push Not at hc
    nlinarith [mul_le_mul_of_nonneg_right hc hp.le]
  have k3 : k = -1 := by
    have c1 : k < 0 := by exact_mod_cast k1
    have c2 : -2 < k := by exact_mod_cast k2
    omega
  rw [hw, k3]; push_cast; ring

lemma cosh_half_pi : Complex.cosh ((Real.pi * I) / 2) = 0 := by
  rw [show (Real.pi * I) / 2 = (Real.pi / 2 : ℂ) * I by ring, Complex.cosh_mul_I,
    Complex.cos_pi_div_two]

lemma sinh_half_pi : Complex.sinh ((Real.pi * I) / 2) = I := by
  rw [show (Real.pi * I) / 2 = (Real.pi / 2 : ℂ) * I by ring, Complex.sinh_mul_I,
    Complex.sin_pi_div_two, one_mul]

/-- Residue at a simple zero of the denominator. -/
lemma RI_quot {L H : ℝ} {a : ℂ} (h1 : |a.re| < L) (h2 : 0 < a.im) (h3 : a.im < H) {c s : ℂ → ℂ}
    (hc : Differentiable ℂ c) (hs : Differentiable ℂ s) (ha0 : c a = 0)
    (hz : ∀ w ∈ Rc L H, c w = 0 → w = a) (hd : deriv c a ≠ 0) :
    RI L H (fun w => s w / c w) = 2 * Real.pi * I * (s a / deriv c a) := by
  have hL : 0 ≤ L := (abs_nonneg _).trans h1.le
  have hH : 0 ≤ H := (h2.trans h3).le
  have hqD : Differentiable ℂ (dslope c a) := by
    rw [← differentiableOn_univ] at hc ⊢
    exact (differentiableOn_dslope univ_mem).mpr hc
  have hqw : ∀ w, w ≠ a → dslope c a w = c w / (w - a) := fun w hw => by
    rw [dslope_of_ne _ hw, slope_def_field, ha0, sub_zero]
  have hUo : IsOpen {w | dslope c a w ≠ 0} := isOpen_ne_fun hqD.continuous continuous_const
  have hRU : Rc L H ⊆ {w | dslope c a w ≠ 0} := fun w hw => by
    rw [mem_ofPred_eq]
    by_cases h : w = a
    · rw [h, dslope_same]; exact hd
    · rw [hqw w h]
      exact div_ne_zero (fun h0 => h (hz w hw h0)) (sub_ne_zero.mpr h)
  have hgD : DifferentiableOn ℂ (fun w => s w / dslope c a w) {w | dslope c a w ≠ 0} :=
    hs.differentiableOn.div hqD.differentiableOn fun w hw => hw
  have e : ∀ w ∈ Rb L H, s w / c w = s w / dslope c a w * (w - a)⁻¹ := fun w hw => by
    have hne := ne_of_interior h1 h2 h3 hw
    have hcw : c w ≠ 0 := fun h0 => hne (by rw [hz w hw.1 h0, sub_self])
    rw [hqw w (sub_ne_zero.mp hne)]
    field_simp
  rw [RI_congr hL hH e, RI_pole_on h1 h2 h3 hUo hRU hgD, dslope_same]

lemma cosh_half_deriv (w : ℂ) :
    HasDerivAt (fun w : ℂ => Complex.cosh (w / 2)) (Complex.sinh (w / 2) / 2) w := by
  have h1 : HasDerivAt (fun w : ℂ => w / 2) (1 / 2) w := (hasDerivAt_id w).div_const 2
  have h2 := h1.ccosh
  rwa [mul_one_div] at h2

lemma gauss_arg (p x : ℂ) : -(p * I - x * I) ^ 2 / 2 = (x - p) ^ 2 / 2 := by
  have h : (p * I - x * I) ^ 2 = -(x - p) ^ 2 := by
    rw [← sub_mul, mul_pow, I_sq]; ring
  rw [h, neg_neg]

lemma gauss_at_pole (x : ℝ) : cexp (-(Real.pi * I - x * I) ^ 2 / 2) =
    ((Real.exp ((x - Real.pi) ^ 2 / 2) : ℝ) : ℂ) := by
  rw [gauss_arg, ofReal_exp, ofReal_div, ofReal_pow, ofReal_sub, ofReal_ofNat]

/-- **The residue at `iπ` is one.** -/
lemma RI_tgs {L : ℝ} (hL : 0 < L) (x : ℝ) :
    RI L (2 * Real.pi) (tgs x) = 2 * Real.pi * I * (Real.exp ((x - Real.pi) ^ 2 / 2) : ℝ) := by
  have hp := Real.pi_pos
  have hsD : Differentiable ℂ fun w : ℂ =>
      Complex.sinh (w / 2) / 2 * cexp (-(w - x * I) ^ 2 / 2) := by fun_prop
  have hcD : Differentiable ℂ fun w : ℂ => Complex.cosh (w / 2) :=
    fun w => (cosh_half_deriv w).differentiableAt
  have hder : deriv (fun w : ℂ => Complex.cosh (w / 2)) (Real.pi * I) = I / 2 := by
    rw [(cosh_half_deriv _).deriv, sinh_half_pi]
  have h := RI_quot (L := L) (H := 2 * Real.pi) (a := Real.pi * I) (by simpa using hL)
    (by simpa using hp) (by simp; linarith) hcD hsD cosh_half_pi
    (fun w hw h0 => cosh_half_zero h0 hw.2.1 hw.2.2) (by rw [hder]; simp)
  have e : tgs x = fun w : ℂ =>
      Complex.sinh (w / 2) / 2 * cexp (-(w - x * I) ^ 2 / 2) / Complex.cosh (w / 2) := by
    funext w
    rw [tgs, Complex.tanh_eq_sinh_div_cosh]
    ring
  rw [e, h, hder, sinh_half_pi, gauss_at_pole]
  congr 1
  have hI : (I / 2 : ℂ) ≠ 0 := by simp
  rw [mul_div_cancel_left₀ _ hI]

/-! ### Remote sides -/

lemma tanh_far {w : ℂ} (h : 2 ≤ |w.re|) : ‖Complex.tanh (w / 2) / 2‖ ≤ 1 := by
  set u := w.re / 2 with hu
  have hre : (w / 2).re = u := by simp [hu]
  have hu1 : 1 ≤ |u| := by rw [hu, abs_div, abs_two]; linarith
  have n1 : ‖cexp (w / 2)‖ = Real.exp u := by rw [Complex.norm_exp, hre]
  have n2 : ‖cexp (-(w / 2))‖ = Real.exp (-u) := by rw [Complex.norm_exp, neg_re, hre]
  have hs : ‖Complex.sinh (w / 2)‖ ≤ (Real.exp u + Real.exp (-u)) / 2 := by
    rw [Complex.sinh, norm_div, Complex.norm_ofNat, ← n1, ← n2]
    gcongr; exact norm_sub_le _ _
  have hc1 : (Real.exp u - Real.exp (-u)) / 2 ≤ ‖Complex.cosh (w / 2)‖ := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat, ← n1, ← n2]
    gcongr; exact norm_sub_le_norm_add _ _
  have hc2 : (Real.exp (-u) - Real.exp u) / 2 ≤ ‖Complex.cosh (w / 2)‖ := by
    rw [Complex.cosh, norm_div, Complex.norm_ofNat, ← n1, ← n2, add_comm]
    gcongr; exact norm_sub_le_norm_add _ _
  have key : ∀ v : ℝ, 1 ≤ v → 3 * Real.exp (-v) ≤ Real.exp v := fun v hv => by
    have h1 : Real.exp v = Real.exp (2 * v) * Real.exp (-v) := by rw [← Real.exp_add]; ring_nf
    rw [h1]; gcongr; linarith [Real.add_one_le_exp (2 * v)]
  have hpos : 0 < ‖Complex.cosh (w / 2)‖ ∧
      Real.exp u + Real.exp (-u) ≤ 4 * ‖Complex.cosh (w / 2)‖ := by
    rcases le_abs.mp hu1 with h' | h'
    · have := key u h'; have := Real.exp_pos (-u)
      exact ⟨by linarith, by linarith⟩
    · have := key (-u) h'; rw [neg_neg] at this; have := Real.exp_pos u
      exact ⟨by linarith, by linarith⟩
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, norm_div, Complex.norm_ofNat, div_div,
    div_le_one (by have := hpos.1; positivity)]
  linarith [hpos.2]

lemma gauss_norm (x : ℝ) (w : ℂ) : ‖cexp (-(w - x * I) ^ 2 / 2)‖ =
    Real.exp (-(w.re ^ 2 - (w.im - x) ^ 2) / 2) := by
  rw [Complex.norm_exp]
  congr 1
  have : -(w - x * I) ^ 2 / 2 = ((-1 / 2 : ℝ) : ℂ) * (w - x * I) ^ 2 := by push_cast; ring
  rw [this, re_ofReal_mul, sq, mul_re]
  simp; ring

lemma side_le {L : ℝ} (hL : 2 ≤ L) (x : ℝ) {s : ℝ} (hs : |s| = L) :
    ‖∫ y in (0:ℝ)..(2 * Real.pi), tgs x (s + y * I)‖ ≤
      Real.exp (-L ^ 2 / 2 + (2 * Real.pi + |x|) ^ 2 / 2) * (2 * Real.pi) := by
  have hp := Real.pi_pos
  refine (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := Real.exp (-L ^ 2 / 2 + (2 * Real.pi + |x|) ^ 2 / 2)) fun y hy => ?_).trans (le_of_eq ?_)
  · rw [uIoc_of_le (by positivity)] at hy
    have r1 : ((s : ℂ) + y * I).re = s := by simp
    have i1 : ((s : ℂ) + y * I).im = y := by simp
    rw [tgs, norm_mul, gauss_norm, r1, i1]
    refine (mul_le_of_le_one_left (Real.exp_nonneg _) (tanh_far (by rw [r1, hs]; exact hL))).trans
      (Real.exp_le_exp.mpr ?_)
    have h1 : s ^ 2 = L ^ 2 := by rw [← hs, sq_abs]
    have h2 : (y - x) ^ 2 ≤ (2 * Real.pi + |x|) ^ 2 := by
      refine sq_le_sq' ?_ ?_
      · linarith [le_abs_self x, hy.1]
      · linarith [neg_abs_le x, hy.2]
    rw [h1]; linarith
  · rw [sub_zero, abs_of_pos (show (0:ℝ) < 2 * Real.pi by positivity)]

/-! ### The kernel along the imaginary axis -/

/-- The integral over a horizontal line. -/
noncomputable def At (x : ℝ) : ℂ := ∫ y : ℝ, tgs x y

lemma tgs_int (x : ℝ) : Integrable fun y : ℝ => tgs x y := by
  have hc : Continuous fun y : ℝ => tgs x y := by
    have h1 : Continuous fun y : ℝ => Complex.tanh ((y : ℂ) / 2) := by
      have : (fun y : ℝ => Complex.tanh ((y : ℂ) / 2)) = fun y : ℝ => ((Real.tanh (y / 2) : ℝ) : ℂ) := by
        funext y; push_cast; rfl
      rw [this]; exact Complex.continuous_ofReal.comp (tanh_cont.comp (by fun_prop))
    unfold tgs; fun_prop
  refine ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.exp (x ^ 2 / 2))).mono' hc.aestronglyMeasurable (Eventually.of_forall fun y => ?_)
  rw [tgs, norm_mul, gauss_norm, ← Real.exp_add]
  have h1 : ‖Complex.tanh ((y : ℂ) / 2) / 2‖ ≤ 1 := by
    have : Complex.tanh ((y : ℂ) / 2) = ((Real.tanh (y / 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, norm_div, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs]
    linarith [Real.abs_tanh_lt_one (y / 2)]
  refine (mul_le_of_le_one_left (Real.exp_nonneg _) h1).trans (Real.exp_le_exp.mpr ?_)
  simp; linarith

/-- The imaginary axis values of the kernel of `tanh(y/2)/2`. -/
lemma kn_axis (x : ℝ) : kn (fun y => (1 / 2) * Real.tanh ((1 / 2) * y)) (x * I) =
    ((√(2 * Real.pi))⁻¹ : ℝ) * At x := by
  rw [kn, integral_gaussianReal_eq_integral_smul one_ne_zero, At, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, tgs, real_smul]
  have e1 : Complex.tanh ((y : ℂ) / 2) = ((Real.tanh (1 / 2 * y) : ℝ) : ℂ) := by
    rw [show 1 / 2 * y = y / 2 by ring]; push_cast; rfl
  have e2 : cexp (-((y : ℂ) - x * I) ^ 2 / 2) =
      cexp (-(y : ℂ) ^ 2 / 2) * cexp (y * (x * I) - (x * I) ^ 2 / 2) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [e1, e2]
  push_cast
  ring

lemma tgs_shift (x y : ℝ) : tgs x (y + (2 * Real.pi : ℝ) * I) = tgs (x - 2 * Real.pi) y := by
  unfold tgs
  have h1 : ((y : ℂ) + (2 * Real.pi : ℝ) * I) / 2 = y / 2 + Real.pi * I := by push_cast; ring
  rw [h1, Complex.tanh_add_pi_mul_I]
  congr 2
  push_cast; ring

/-- One contour shift. -/
theorem At_shift (x : ℝ) : At x - At (x - 2 * Real.pi) =
    2 * Real.pi * I * (Real.exp ((x - Real.pi) ^ 2 / 2) : ℝ) := by
  set K : ℝ := (2 * Real.pi + |x|) ^ 2 / 2 with hK
  have ht : ∀ x, Tendsto (fun L : ℝ => ∫ y in (-L)..L, tgs x y) atTop (𝓝 (At x)) := fun x =>
    intervalIntegral_tendsto_integral (tgs_int x) tendsto_neg_atTop_atBot tendsto_id
  have hdec : Tendsto (fun L : ℝ => Real.exp (-L ^ 2 / 2 + K) * (2 * Real.pi)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℝ => -L ^ 2 / 2 + K) atTop atBot := by
      refine tendsto_atBot_add_const_right _ _ ?_
      refine (tendsto_neg_atTop_atBot.comp
        ((tendsto_pow_atTop (α := ℝ) two_ne_zero).atTop_div_const two_pos)).congr fun L => ?_
      simp only [Function.comp]; ring
    simpa using (Real.tendsto_exp_atBot.comp h1).mul_const (2 * Real.pi)
  have hs : ∀ σ : ℝ → ℝ, (∀ L, 2 ≤ L → |σ L| = L) → Tendsto (fun L : ℝ =>
      ∫ y in (0:ℝ)..(2 * Real.pi), tgs x (σ L + y * I)) atTop (𝓝 0) := fun σ hσ => by
    refine squeeze_zero_norm' ?_ hdec
    filter_upwards [eventually_ge_atTop (2:ℝ)] with L hL
    exact side_le hL x (hσ L hL)
  have s1 := hs (fun L => L) fun L hL => abs_of_nonneg (by linarith)
  have s2 := hs (fun L => -L) fun L hL => by rw [abs_neg, abs_of_nonneg (by linarith)]
  have hlim : Tendsto (fun L : ℝ => RI L (2 * Real.pi) (tgs x)) atTop
      (𝓝 (At x - At (x - 2 * Real.pi) + I * 0 - I * 0)) := by
    refine ((((ht x).sub (ht (x - 2 * Real.pi))).add (s1.const_mul I)).sub
      (s2.const_mul I)).congr fun L => ?_
    unfold RI
    simp only [tgs_shift, ofReal_neg]
  have hconst : Tendsto (fun L : ℝ => RI L (2 * Real.pi) (tgs x)) atTop
      (𝓝 (2 * Real.pi * I * (Real.exp ((x - Real.pi) ^ 2 / 2) : ℝ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with L hL
    exact (RI_tgs hL x).symm
  have := tendsto_nhds_unique hlim hconst
  simpa using this

/-- `k` contour shifts. -/
theorem At_shifts (x : ℝ) (k : ℕ) : At x - At (x - 2 * Real.pi * k) =
    2 * Real.pi * I * ((∑ j ∈ Finset.range k,
      Real.exp ((x - (2 * j + 1) * Real.pi) ^ 2 / 2) : ℝ) : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := At_shift (x - 2 * Real.pi * k)
    rw [Finset.sum_range_succ, ofReal_add, mul_add, ← ih]
    have e1 : x - 2 * Real.pi * k - 2 * Real.pi = x - 2 * Real.pi * ((k + 1 : ℕ) : ℝ) := by
      push_cast; ring
    have e2 : x - 2 * Real.pi * k - Real.pi = x - (2 * k + 1) * Real.pi := by ring
    rw [e1, e2] at h
    rw [← h]; ring

end InfoTheory.PaperProofs.PolygonalGaussianSupport
