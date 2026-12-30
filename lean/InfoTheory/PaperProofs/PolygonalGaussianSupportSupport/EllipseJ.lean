import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.EllipseNoise

/-!
# The function `J_a(x) = E log cosh(a(x+Z))`

Derivatives, strict concavity of `t ↦ J_a(√t)`, and elementary bounds.
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

/-- `J_a(x) = E log cosh(a(x+Z₁))` with `Z₁ ~ N(0,1)`. -/
noncomputable def Jc (a x : ℝ) : ℝ := ∫ z, Real.log (Real.cosh (a * (x + z))) ∂(gaussianReal 0 1)

/-- First derivative. -/
noncomputable def J1 (a x : ℝ) : ℝ := ∫ z, a * Real.tanh (a * (x + z)) ∂ga

/-- Second derivative. -/
noncomputable def J2 (a x : ℝ) : ℝ := ∫ z, a ^ 2 * (1 - Real.tanh (a * (x + z)) ^ 2) ∂ga

/-- The third derivative of `log cosh (a ·)` up to sign. -/
noncomputable def t3 (a y : ℝ) : ℝ :=
  2 * a ^ 3 * (Real.tanh (a * y) * (1 - Real.tanh (a * y) ^ 2))

/-! ### Averages against the standard Gaussian law -/

lemma ga_neg (g : ℝ → ℝ) : ∫ y, g (-y) ∂ga = ∫ y, g y ∂ga := by
  have h : ga.map (fun y => -y) = ga := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  conv_rhs => rw [← h]
  exact ((Homeomorph.neg ℝ).measurableEmbedding.integral_map g).symm

lemma ga_shift_int {f : ℝ → ℝ} (hf : Continuous f) {A a : ℝ} (h : ∀ y, |f y| ≤ A * Real.exp (a * |y|))
    (ha : 0 ≤ a) (hA : 0 ≤ A) (x : ℝ) : Integrable (fun z => f (x + z)) ga :=
  Noise.int_shift (N := ln) hf (by simpa using h) ha hA x

lemma ga_bdd_int {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (h : ∀ y, |f y| ≤ C) (x : ℝ) :
    Integrable (fun z => f (x + z)) ga :=
  (integrable_const C).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Eventually.of_forall fun z => h _)

lemma ga_ref {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    ∫ z, f (x + z) ∂ga = ∫ y, f y * Real.exp (x * y - x * x / 2) ∂ga := by
  have h := Noise.int_ref (N := ln) hf x
  simpa [Noise.den, ln] using h

/-- Differentiation of a Gaussian average with bounded derivative. -/
lemma ga_deriv {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) (hc : Continuous f') {C : ℝ}
    (hb : ∀ y, |f' y| ≤ C) (hi : ∀ x, Integrable (fun z => f (x + z)) ga) (x : ℝ) :
    HasDerivAt (fun x => ∫ z, f (x + z) ∂ga) (∫ z, f' (x + z) ∂ga) x :=
  (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun x z => f (x + z))
    (F' := fun x z => f' (x + z)) (bound := fun _ => C) (s := univ) univ_mem
    (Eventually.of_forall fun x => (hi x).aestronglyMeasurable) (hi x)
    (hc.comp (by fun_prop : Continuous fun z : ℝ => x + z)).aestronglyMeasurable
    (Eventually.of_forall fun z y _ => hb _) (integrable_const _)
    (Eventually.of_forall fun z y _ => (hf (y + z)).comp_add_const y z)).2

/-- An odd function that is positive on the right has a positive average around `x > 0`. -/
lemma ga_odd_pos {f : ℝ → ℝ} (hf : Continuous f) (ho : ∀ y, f (-y) = -f y) {C : ℝ}
    (hb : ∀ y, |f y| ≤ C) (hp : ∀ y, 0 < y → 0 < f y) {x : ℝ} (hx : 0 < x) :
    0 < ∫ z, f (x + z) ∂ga := by
  set g : ℝ → ℝ := fun y => f y * Real.exp (x * y - x * x / 2) with hg
  have hgc : Continuous g := by fun_prop
  have hgi : Integrable g ga := by
    refine ((ga_moment x).const_mul C).mono' hgc.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    refine mul_le_mul (hb y) (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      ((abs_nonneg _).trans (hb y))
    nlinarith [le_abs_self y, mul_self_nonneg x]
  have hgi' : Integrable (fun y => g (-y)) ga := by
    have h : ga.map (fun y => -y) = ga := by simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    rw [← h] at hgi
    exact (Homeomorph.neg ℝ).measurableEmbedding.integrable_map_iff.mp hgi
  have e : ∀ y, g y + g (-y) =
      f y * (Real.exp (x * y - x * x / 2) - Real.exp (x * (-y) - x * x / 2)) := fun y => by
    simp only [hg, ho]; ring
  have hpos : ∀ y, y ≠ 0 → 0 < g y + g (-y) := fun y hy => by
    rw [e]
    rcases lt_or_gt_of_ne hy with h | h
    · have h1 : f y < 0 := by
        have := hp (-y) (by linarith); rw [ho] at this; linarith
      refine mul_pos_of_neg_of_neg h1 (sub_neg.mpr (Real.exp_lt_exp.mpr ?_))
      nlinarith
    · refine mul_pos (hp y h) (sub_pos.mpr (Real.exp_lt_exp.mpr ?_))
      nlinarith
  have h0 : 0 ≤ᵐ[ga] fun y => g y + g (-y) := Eventually.of_forall fun y => by
    by_cases hy : y = 0
    · have h1 : f 0 = 0 := by have := ho 0; rw [neg_zero] at this; linarith
      simp [hy, hg, h1]
    · exact (hpos y hy).le
  have h2 : 0 < ∫ y, (g y + g (-y)) ∂ga := by
    rw [integral_pos_iff_support_of_nonneg_ae h0 (hgi.add hgi')]
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    have h3 : ga ({0}ᶜ : Set ℝ) = 1 := by
      rw [prob_compl_eq_one_iff (measurableSet_singleton _)]; exact measure_singleton _
    refine lt_of_lt_of_le (by rw [h3]; exact one_pos) (measure_mono (μ := ga) fun y hy => ?_)
    exact (hpos y hy).ne'
  rw [integral_add hgi hgi', ga_neg g] at h2
  rw [ga_ref hf x]
  linarith

/-! ### Derivatives -/

lemma tanh_deriv (y : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh y ^ 2) y := by
  have h := (Real.hasDerivAt_sinh y).div (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  have e : Real.tanh = fun y => Real.sinh y / Real.cosh y :=
    funext fun y => Real.tanh_eq_sinh_div_cosh y
  rw [e]
  refine h.congr_deriv ?_
  have := (Real.cosh_pos y).ne'
  field_simp

lemma tanh_cont : Continuous Real.tanh :=
  continuous_iff_continuousAt.mpr fun y => (tanh_deriv y).continuousAt

lemma tanh_sq (y : ℝ) : 0 < 1 - Real.tanh y ^ 2 ∧ 1 - Real.tanh y ^ 2 ≤ 1 := by
  have h := abs_lt.mp (Real.abs_tanh_lt_one y)
  exact ⟨by nlinarith, by nlinarith [sq_nonneg (Real.tanh y)]⟩

lemma tanh_pos {y : ℝ} (h : 0 < y) : 0 < Real.tanh y := by
  rw [Real.tanh_eq_sinh_div_cosh]; exact div_pos (Real.sinh_pos_iff.mpr h) (Real.cosh_pos y)

lemma lin_deriv (a y : ℝ) : HasDerivAt (fun y => a * y) a y := by
  simpa using (hasDerivAt_id y).const_mul a

lemma lc_deriv (a y : ℝ) :
    HasDerivAt (fun y => Real.log (Real.cosh (a * y))) (a * Real.tanh (a * y)) y := by
  have h := ((Real.hasDerivAt_cosh (a * y)).comp y (lin_deriv a y)).log (Real.cosh_pos _).ne'
  refine h.congr_deriv ?_
  rw [Real.tanh_eq_sinh_div_cosh]
  simp only [Function.comp]
  ring

lemma th_deriv (a y : ℝ) :
    HasDerivAt (fun y => a * Real.tanh (a * y)) (a ^ 2 * (1 - Real.tanh (a * y) ^ 2)) y := by
  refine (((tanh_deriv (a * y)).comp y (lin_deriv a y)).const_mul a).congr_deriv ?_
  ring

lemma se_deriv (a y : ℝ) :
    HasDerivAt (fun y => a ^ 2 * (1 - Real.tanh (a * y) ^ 2)) (-t3 a y) y := by
  refine ((((tanh_deriv (a * y)).comp y (lin_deriv a y)).pow 2).const_sub 1 |>.const_mul
    (a ^ 2)).congr_deriv ?_
  simp only [t3, Function.comp]
  ring

lemma lc_nonneg (u : ℝ) : 0 ≤ Real.log (Real.cosh u) := Real.log_nonneg (Real.one_le_cosh u)

lemma lc_le_sq (u : ℝ) : Real.log (Real.cosh u) ≤ u ^ 2 / 2 := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos u)]; exact Real.cosh_le_exp_half_sq u

lemma lc_le_abs (u : ℝ) : Real.log (Real.cosh u) ≤ |u| := by
  rw [Real.log_le_iff_le_exp (Real.cosh_pos u), ← Real.cosh_abs, Real.cosh_eq]
  have := Real.exp_le_exp.mpr (by linarith [abs_nonneg u] : -|u| ≤ |u|)
  linarith

lemma lc_cont (a : ℝ) : Continuous fun y => Real.log (Real.cosh (a * y)) :=
  continuous_iff_continuousAt.mpr fun y => (lc_deriv a y).continuousAt

lemma lc_growth (a y : ℝ) : |Real.log (Real.cosh (a * y))| ≤ 1 * Real.exp (|a| * |y|) := by
  rw [abs_of_nonneg (lc_nonneg _), one_mul, ← abs_mul]
  exact (lc_le_abs _).trans (by linarith [Real.add_one_le_exp |a * y|])

lemma lc_int (a x : ℝ) : Integrable (fun z => Real.log (Real.cosh (a * (x + z)))) ga :=
  ga_shift_int (f := fun y => Real.log (Real.cosh (a * y))) (lc_cont a) (lc_growth a)
    (abs_nonneg a) zero_le_one x

lemma th_cont (a : ℝ) : Continuous fun y => a * Real.tanh (a * y) :=
  continuous_const.mul (tanh_cont.comp (by fun_prop))

lemma th_bdd (a y : ℝ) : |a * Real.tanh (a * y)| ≤ |a| := by
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_tanh_lt_one _).le

lemma se_cont (a : ℝ) : Continuous fun y => a ^ 2 * (1 - Real.tanh (a * y) ^ 2) :=
  continuous_const.mul (continuous_const.sub ((tanh_cont.comp (by fun_prop)).pow 2))

lemma se_bdd (a y : ℝ) : |a ^ 2 * (1 - Real.tanh (a * y) ^ 2)| ≤ a ^ 2 := by
  obtain ⟨h1, h2⟩ := tanh_sq (a * y)
  rw [abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (sq_nonneg a) h2

lemma t3_cont (a : ℝ) : Continuous (t3 a) := by
  have h : Continuous fun y => Real.tanh (a * y) := tanh_cont.comp (by fun_prop)
  unfold t3; fun_prop

lemma t3_bdd (a y : ℝ) : |t3 a y| ≤ |2 * a ^ 3| := by
  obtain ⟨h1, h2⟩ := tanh_sq (a * y)
  rw [t3, abs_mul (2 * a ^ 3), abs_mul (Real.tanh _), abs_of_pos h1]
  refine mul_le_of_le_one_right (abs_nonneg _) ?_
  exact mul_le_one₀ (Real.abs_tanh_lt_one _).le h1.le h2

lemma Jc_deriv (a x : ℝ) : HasDerivAt (Jc a) (J1 a x) x :=
  ga_deriv (lc_deriv a) (th_cont a) (th_bdd a) (lc_int a) x

lemma J1_deriv (a x : ℝ) : HasDerivAt (J1 a) (J2 a x) x :=
  ga_deriv (th_deriv a) (se_cont a) (se_bdd a) (fun x => ga_bdd_int (th_cont a) (th_bdd a) x) x

lemma J2_deriv (a x : ℝ) : HasDerivAt (J2 a) (∫ z, -t3 a (x + z) ∂ga) x :=
  ga_deriv (se_deriv a) (t3_cont a).neg (fun y => by rw [abs_neg]; exact t3_bdd a y)
    (fun x => ga_bdd_int (se_cont a) (se_bdd a) x) x

lemma Jc_even (a x : ℝ) : Jc a (-x) = Jc a x := by
  have h := ga_neg fun z => Real.log (Real.cosh (a * (-x + z)))
  rw [Jc, ← h, Jc]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only
  rw [← Real.cosh_neg]; congr 2; ring

lemma J1_zero (a : ℝ) : J1 a 0 = 0 := by
  have h := ga_neg fun z => a * Real.tanh (a * (0 + z))
  have e : ∀ z, a * Real.tanh (a * (0 + -z)) = -(a * Real.tanh (a * (0 + z))) := fun z => by
    rw [show a * (0 + -z) = -(a * (0 + z)) by ring, Real.tanh_neg]; ring
  simp only [e] at h
  rw [integral_neg] at h
  unfold J1; linarith

variable {a : ℝ}

lemma J1_pos (ha : 0 < a) {x : ℝ} (hx : 0 < x) : 0 < J1 a x :=
  ga_odd_pos (f := fun y => a * Real.tanh (a * y)) (th_cont a)
    (fun y => by rw [mul_neg, Real.tanh_neg]; ring) (th_bdd a)
    (fun y hy => mul_pos ha (tanh_pos (mul_pos ha hy))) hx

lemma J3_neg (ha : 0 < a) {x : ℝ} (hx : 0 < x) : ∫ z, -t3 a (x + z) ∂ga < 0 := by
  rw [integral_neg]
  refine neg_neg_of_pos (ga_odd_pos (f := t3 a) (t3_cont a) (fun y => ?_) (t3_bdd a)
    (fun y hy => ?_) hx)
  · simp only [t3]; rw [mul_neg, Real.tanh_neg]; ring
  · exact mul_pos (by positivity) (mul_pos (tanh_pos (mul_pos ha hy)) (tanh_sq _).1)

/-- `J'' > 0` and `J'' ≤ a²`. -/
lemma J2_bounds (ha : 0 < a) (x : ℝ) : 0 < J2 a x ∧ J2 a x ≤ a ^ 2 := by
  have hi := ga_bdd_int (se_cont a) (se_bdd a) x
  constructor
  · have h0 : ∀ z, 0 < a ^ 2 * (1 - Real.tanh (a * (x + z)) ^ 2) := fun z =>
      mul_pos (by positivity) (tanh_sq _).1
    rw [J2, integral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun z => (h0 z).le) hi]
    have : Function.support (fun z => a ^ 2 * (1 - Real.tanh (a * (x + z)) ^ 2)) = univ :=
      eq_univ_of_forall fun z => (h0 z).ne'
    rw [this, measure_univ]; exact one_pos
  · have h := integral_mono hi (integrable_const (a ^ 2))
      fun z => (le_abs_self _).trans (se_bdd a (x + z))
    simpa [J2] using h

/-- `J'(x)/x` decreases strictly. -/
lemma ratio_anti (ha : 0 < a) : StrictAntiOn (fun x => J1 a x / x) (Ioi 0) := by
  have hh : ∀ x, HasDerivAt (fun x => x * J2 a x - J1 a x) (x * ∫ z, -t3 a (x + z) ∂ga) x :=
    fun x => by
      refine (((hasDerivAt_id x).mul (J2_deriv a x)).sub (J1_deriv a x)).congr_deriv ?_
      simp only [id]; ring
  have h1 : StrictAntiOn (fun x => x * J2 a x - J1 a x) (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici 0)
      (fun x _ => (hh x).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Ici, mem_Ioi] at hx
    rw [(hh x).deriv]
    exact mul_neg_of_pos_of_neg hx (J3_neg ha hx)
  have h2 : ∀ x, 0 < x → x * J2 a x - J1 a x < 0 := fun x hx => by
    have := h1 (self_mem_Ici) (mem_Ici.mpr hx.le) hx
    simpa [J1_zero] using this
  have hd : ∀ x, 0 < x → HasDerivAt (fun x => J1 a x / x) ((J2 a x * x - J1 a x * 1) / x ^ 2) x :=
    fun x hx => (J1_deriv a x).div (hasDerivAt_id x) hx.ne'
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hd x hx).deriv]
  exact div_neg_of_neg_of_pos (by linarith [h2 x hx]) (by have : 0 < x := hx; positivity)

/-- **Strict concavity of `u ↦ J_a(√u)`.** -/
theorem Jc_sqrt_concave (ha : 0 < a) : StrictConcaveOn ℝ (Ici 0) fun u => Jc a (√u) := by
  have hd : ∀ u : ℝ, 0 < u → HasDerivAt (fun u => Jc a (√u)) (J1 a (√u) * (1 / (2 * √u))) u :=
    fun u hu => (Jc_deriv a (√u)).comp u (Real.hasDerivAt_sqrt hu.ne')
  refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ici 0) ?_ ?_
  · exact ((continuous_iff_continuousAt.mpr fun x => (Jc_deriv a x).continuousAt).comp
      Real.continuous_sqrt).continuousOn
  · rw [interior_Ici]
    intro u hu v hv huv
    rw [(hd u hu).deriv, (hd v hv).deriv]
    have h := ratio_anti ha (mem_Ioi.mpr (Real.sqrt_pos.mpr hu)) (mem_Ioi.mpr (Real.sqrt_pos.mpr hv))
      (Real.sqrt_lt_sqrt (le_of_lt hu) huv)
    simp only at h
    have e : ∀ w : ℝ, J1 a (√w) * (1 / (2 * √w)) = J1 a (√w) / √w / 2 := fun w => by
      rw [div_div, mul_one_div, mul_comm 2]
    rw [e, e]; linarith

/-- Chord inequality at the endpoints `0` and `c²`. -/
lemma Jc_chord (ha : 0 < a) {c x θ : ℝ} (hc : 0 < c) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hx : x ^ 2 = θ * c ^ 2) : (1 - θ) * Jc a 0 + θ * Jc a c ≤ Jc a x ∧
      (0 < θ → θ < 1 → (1 - θ) * Jc a 0 + θ * Jc a c < Jc a x) := by
  have hs : √(x ^ 2) = |x| := Real.sqrt_sq_eq_abs x
  have hJ : Jc a |x| = Jc a x := by
    rcases abs_choice x with h | h <;> rw [h]
    exact Jc_even a x
  have hstrict : 0 < θ → θ < 1 → (1 - θ) * Jc a 0 + θ * Jc a c < Jc a x := fun h0 h1 => by
    have h := (Jc_sqrt_concave ha).2 (self_mem_Ici (a := (0:ℝ))) (mem_Ici.mpr (sq_nonneg c))
      (by positivity : (0:ℝ) ≠ c ^ 2) (sub_pos.mpr h1) h0 (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.sqrt_zero] at h
    rwa [← hx, hs, hJ, Real.sqrt_sq hc.le] at h
  refine ⟨?_, hstrict⟩
  rcases eq_or_lt_of_le hθ with h | h
  · rw [← h] at hx ⊢
    have : x = 0 := by simpa using hx
    simp [this]
  · rcases eq_or_lt_of_le hθ1 with h1 | h1
    · rw [h1, one_mul] at hx
      have : Jc a x = Jc a c := by
        rw [← hJ, ← hs, hx, Real.sqrt_sq hc.le]
      rw [this, h1]; linarith
    · exact (hstrict h h1).le

lemma Jc_zero_lt (ha : 0 < a) {c : ℝ} (hc : 0 < c) : Jc a 0 < Jc a c := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x _ => (Jc_deriv a x).continuousAt.continuousWithinAt) (fun x hx => ?_)
    self_mem_Ici (mem_Ici.mpr hc.le) hc
  rw [interior_Ici] at hx
  rw [(Jc_deriv a x).deriv]; exact J1_pos ha hx

/-- `J_a(x) - J_a(0) ≤ a²x²/2`. -/
lemma Jc_sub_le (ha : 0 < a) {x : ℝ} (hx : 0 ≤ x) : Jc a x - Jc a 0 ≤ a ^ 2 * x ^ 2 / 2 := by
  have h1 : ∀ y, 0 ≤ y → J1 a y ≤ a ^ 2 * y := fun y hy => by
    have hd : ∀ y, HasDerivAt (fun y => J1 a y - a ^ 2 * y) (J2 a y - a ^ 2) y := fun y =>
      (J1_deriv a y).sub (lin_deriv (a ^ 2) y)
    have := antitone_of_deriv_nonpos (fun y => (hd y).differentiableAt)
      (fun y => by rw [(hd y).deriv]; linarith [(J2_bounds ha y).2]) hy
    simp only [J1_zero] at this; linarith
  have hd : ∀ y, HasDerivAt (fun y => Jc a y - a ^ 2 / 2 * y ^ 2) (J1 a y - a ^ 2 * y) y := fun y => by
    refine ((Jc_deriv a y).sub (((hasDerivAt_id y).pow 2).const_mul (a ^ 2 / 2))).congr_deriv ?_
    simp only [id]; ring
  have := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt)
    (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    (fun y hy => by
      rw [interior_Ici] at hy
      rw [(hd y).deriv]; linarith [h1 y (le_of_lt hy)]) self_mem_Ici (mem_Ici.mpr hx) hx
  simp only at this
  nlinarith

/-- `J_a` is `a`-Lipschitz. -/
lemma Jc_lip (ha : 0 < a) {x y : ℝ} (h : x ≤ y) : Jc a y - Jc a x ≤ a * (y - x) := by
  have h1 : ∀ x, J1 a x ≤ a := fun x => by
    have := integral_mono (ga_bdd_int (th_cont a) (th_bdd a) x) (integrable_const a) fun z => by
      have := (le_abs_self _).trans (th_bdd a (x + z)); rwa [abs_of_pos ha] at this
    simpa [J1] using this
  have hd : ∀ y, HasDerivAt (fun y => Jc a y - a * y) (J1 a y - a) y := fun y =>
    (Jc_deriv a y).sub (lin_deriv a y)
  have := antitone_of_deriv_nonpos (fun y => (hd y).differentiableAt)
    (fun y => by rw [(hd y).deriv]; linarith [h1 y]) h
  simp only at this; linarith

/-- `0 ≤ J_a(0) ≤ a²/2`. -/
lemma Jc_zero_bounds (a : ℝ) : 0 ≤ Jc a 0 ∧ Jc a 0 ≤ a ^ 2 / 2 := by
  refine ⟨integral_nonneg fun z => lc_nonneg _, ?_⟩
  have h2 : Integrable (fun z : ℝ => z ^ 2) ga :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hv : ∫ z, z ^ 2 ∂ga = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop)] at h
    simpa using h
  have h := integral_mono (lc_int a 0) (h2.const_mul (a ^ 2 / 2)) fun z => by
    have := lc_le_sq (a * (0 + z)); simp only; nlinarith
  rw [integral_const_mul, hv, mul_one] at h
  exact h

end InfoTheory.PaperProofs.PolygonalGaussianSupport
