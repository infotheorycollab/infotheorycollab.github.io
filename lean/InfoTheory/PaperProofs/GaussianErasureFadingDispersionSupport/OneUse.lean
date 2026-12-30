import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.Model
import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.GaussianCumulants

/-!
# One channel use: information density, its mean and variance, and the reference laws

`P` is the power, `s h = 1 + P h ^ 2`.  The function `c'` is a measurable minorant of
`c h = log (s h) / 2`; the choice `c' = c` gives the information density itself, and a truncated
`c'` handles gain laws with only two logarithmic moments.
-/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

/-- Conditional output variance under a Gaussian input of power `P`. -/
noncomputable def sfun (P h : ℝ) : ℝ := 1 + P * h ^ 2
/-- Conditional capacity at gain `h`, in nats. -/
noncomputable def cfun (P h : ℝ) : ℝ := Real.log (1 + P * h ^ 2) / 2
/-- Mean sensitivity to symbol energy. -/
noncomputable def bfun (P h : ℝ) : ℝ := h ^ 2 / (2 * (1 + P * h ^ 2))

lemma sfun_pos {P : ℝ} (hP : 0 < P) (h : ℝ) : 0 < sfun P h := by unfold sfun; positivity
lemma one_le_sfun {P : ℝ} (hP : 0 < P) (h : ℝ) : 1 ≤ sfun P h := by
  unfold sfun; have : 0 ≤ P * h ^ 2 := by positivity
  linarith
lemma cfun_nonneg {P : ℝ} (hP : 0 < P) (h : ℝ) : 0 ≤ cfun P h :=
  div_nonneg (Real.log_nonneg (one_le_sfun hP h)) two_pos.le
lemma bfun_nonneg {P : ℝ} (hP : 0 < P) (h : ℝ) : 0 ≤ bfun P h := by unfold bfun; positivity
lemma P_mul_bfun {P : ℝ} (hP : 0 < P) (h : ℝ) : 2 * P * bfun P h = 1 - 1 / sfun P h := by
  have := (sfun_pos hP h).ne'
  unfold bfun sfun at *; field_simp; ring
lemma P_mul_bfun_le {P : ℝ} (hP : 0 < P) (h : ℝ) : P * bfun P h ≤ 1 / 2 := by
  have h1 := P_mul_bfun hP h
  have : 0 < 1 / sfun P h := one_div_pos.2 (sfun_pos hP h)
  linarith
lemma bfun_le {P : ℝ} (hP : 0 < P) (h : ℝ) : bfun P h ≤ 1 / (2 * P) := by
  rw [le_div_iff₀ (by positivity)]; linarith [P_mul_bfun_le hP h]
lemma measurable_cfun (P : ℝ) : Measurable (cfun P) := by unfold cfun; fun_prop
lemma measurable_bfun (P : ℝ) : Measurable (bfun P) := by unfold bfun; fun_prop
lemma measurable_sfun (P : ℝ) : Measurable (sfun P) := by unfold sfun; fun_prop

/-- Information density of an observation `(h, y)` at input `x`, with `c'` in place of `c`. -/
noncomputable def idens (P : ℝ) (c' : ℝ → ℝ) (x : ℝ) (o : ℝ × ℝ) : ℝ :=
  c' o.1 + o.2 ^ 2 / (2 * sfun P o.1) - (o.2 - o.1 * x) ^ 2 / 2

lemma measurable_idens (P : ℝ) {c' : ℝ → ℝ} (hc : Measurable c') (x : ℝ) :
    Measurable (idens P c' x) := by
  have := measurable_sfun P
  unfold idens; fun_prop

lemma idens_receive {P : ℝ} (hP : 0 < P) (c' : ℝ → ℝ) (x h z : ℝ) :
    idens P c' x (receive x (h, z)) = c' h + bfun P h * (x ^ 2 - P) +
      (h * x / sfun P h * z + -(P * bfun P h) * (z ^ 2 - 1)) := by
  have := (sfun_pos hP h).ne'
  simp only [idens, receive, bfun]
  unfold sfun at *
  field_simp
  ring

/-- Density against the zero-input output of the law with conditional output variance `v h`. -/
noncomputable def refDens (v : ℝ → ℝ) (o : ℝ × ℝ) : ℝ :=
  Real.exp (-(Real.log (v o.1) / 2) + o.2 ^ 2 / 2 - o.2 ^ 2 / (2 * v o.1))

lemma measurable_refDens {v : ℝ → ℝ} (hv : Measurable v) : Measurable (refDens v) := by
  unfold refDens; fun_prop

lemma lr_eq_idens {P : ℝ} (hP : 0 < P) (x : ℝ) (o : ℝ × ℝ) :
    lr x o = Real.exp (idens P (cfun P) x o) * refDens (sfun P) o := by
  rw [lr, refDens, ← Real.exp_add]
  congr 1
  simp only [idens, cfun, sfun]
  ring

lemma gaussian_scale {v : ℝ} (hv : 0 < v) :
    (gaussianReal 0 1).withDensity (fun y => ENNReal.ofReal
      (Real.exp (-(Real.log v / 2) + y ^ 2 / 2 - y ^ 2 / (2 * v)))) =
      (gaussianReal 0 1).map (fun z => √v * z) := by
  have hv' : NNReal.mk (√v ^ 2) (sq_nonneg _) * 1 ≠ 0 := by
    rw [mul_one]
    intro h
    have h2 : √v ^ 2 = 0 := congrArg NNReal.toReal h
    rw [Real.sq_sqrt hv.le] at h2
    exact hv.ne' h2
  rw [gaussianReal_map_const_mul, gaussianReal_of_var_ne_zero _ one_ne_zero,
    gaussianReal_of_var_ne_zero _ hv', ← withDensity_mul _ (measurable_gaussianPDF _ _)
      (by fun_prop)]
  congr 1
  ext y
  simp only [Pi.mul_apply, gaussianPDF]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, NNReal.coe_mk, mul_zero, sub_zero]
  rw [Real.sq_sqrt hv.le, mul_assoc, ← Real.exp_add]
  have h1 : (√(2 * Real.pi * v))⁻¹ = (√(2 * Real.pi))⁻¹ * Real.exp (-(Real.log v / 2)) := by
    rw [Real.sqrt_mul (by positivity), mul_inv]
    congr 1
    rw [Real.exp_neg, Real.exp_half, Real.exp_log hv]
  rw [h1, mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

/-- The reference law as an image of the gain-noise law. -/
lemma refDens_map {v : ℝ → ℝ} (hv : Measurable v) (hpos : ∀ h, 0 < v h) :
    (useLaw μH).map (fun o => (o.1, √(v o.1) * o.2)) =
      (useLaw μH).withDensity (fun o => ENNReal.ofReal (refDens v o)) := by
  have hm : Measurable (fun o : ℝ × ℝ => (o.1, √(v o.1) * o.2)) := by fun_prop
  ext s hs
  rw [Measure.map_apply hm hs, withDensity_apply _ hs, useLaw,
    Measure.prod_apply (hm hs), ← lintegral_indicator hs,
    lintegral_prod _ (((measurable_refDens hv).ennreal_ofReal.indicator hs).aemeasurable)]
  refine lintegral_congr fun h => ?_
  have hs' : MeasurableSet (Prod.mk h ⁻¹' s) := measurable_prodMk_left hs
  have e1 : (gaussianReal 0 1) (Prod.mk h ⁻¹' ((fun o : ℝ × ℝ => (o.1, √(v o.1) * o.2)) ⁻¹' s)) =
      ((gaussianReal 0 1).map (fun z => √(v h) * z)) (Prod.mk h ⁻¹' s) := by
    rw [Measure.map_apply (by fun_prop) hs']; rfl
  rw [e1, ← gaussian_scale (hpos h), withDensity_apply _ hs', ← lintegral_indicator hs']
  rfl

lemma lintegral_refDens {v : ℝ → ℝ} (hv : Measurable v) (hpos : ∀ h, 0 < v h)
    {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ o, ENNReal.ofReal (refDens v o) * g o ∂useLaw μH =
      ∫⁻ o, g (o.1, √(v o.1) * o.2) ∂useLaw μH := by
  have hm : Measurable (fun o : ℝ × ℝ => (o.1, √(v o.1) * o.2)) := by fun_prop
  rw [← lintegral_map hg hm, refDens_map hv hpos,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_refDens hv).ennreal_ofReal hg]
  rfl

/-! ### Gaussian moments -/

/-- The majorant `(1 + z ^ 2) ^ k`. -/
noncomputable def gm (k : ℕ) : ℝ := ∫ z, (1 + z ^ 2) ^ k ∂gaussianReal 0 1

lemma integrable_pow_gaussian (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ℝ≥0∞) (by simp)).integrable_norm_pow'
  exact (integrable_norm_iff (by fun_prop)).1 (by simpa using h)

lemma integrable_gm (k : ℕ) : Integrable (fun z : ℝ => (1 + z ^ 2) ^ k) (gaussianReal 0 1) := by
  have : (fun z : ℝ => (1 + z ^ 2) ^ k) =
      fun z => ∑ m ∈ Finset.range (k + 1), z ^ (2 * m) * (k.choose m : ℝ) := by
    ext z
    rw [add_comm, add_pow]
    exact Finset.sum_congr rfl fun m _ => by rw [one_pow, mul_one, pow_mul]
  rw [this]
  exact integrable_finsetSum _ fun m _ => (integrable_pow_gaussian _).mul_const _

lemma one_le_gm (k : ℕ) : 1 ≤ gm k := by
  have h : ∫ _z : ℝ, (1 : ℝ) ∂gaussianReal 0 1 ≤ gm k :=
    integral_mono (integrable_const _) (integrable_gm k) fun z =>
      one_le_pow₀ (by nlinarith [sq_nonneg z])
  simpa using h

lemma gm_nonneg (k : ℕ) : 0 ≤ gm k := zero_le_one.trans (one_le_gm k)

lemma integrable_mul_gm {f : ℝ → ℝ} (hf : Integrable f μH) (k : ℕ) :
    Integrable (fun o : ℝ × ℝ => f o.1 * (1 + o.2 ^ 2) ^ k) (useLaw μH) :=
  hf.mul_prod (integrable_gm k)

lemma integral_mul_gm (f : ℝ → ℝ) (k : ℕ) :
    ∫ o, f o.1 * (1 + o.2 ^ 2) ^ k ∂useLaw μH = (∫ h, f h ∂μH) * gm k :=
  integral_prod_mul f fun z => (1 + z ^ 2) ^ k

lemma integral_quartic (a0 a1 a2 a3 a4 : ℝ) :
    ∫ z, (a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3 + a4 * z ^ 4) ∂gaussianReal 0 1 =
      a0 + a2 + 3 * a4 := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := standardGaussian_first_six
  have i1 : Integrable (fun z : ℝ => z) (gaussianReal 0 1) := by
    simpa using integrable_pow_gaussian 1
  have i2 := integrable_pow_gaussian 2
  have i3 := integrable_pow_gaussian 3
  have i4 := integrable_pow_gaussian 4
  have j0 : Integrable (fun _ : ℝ => a0) (gaussianReal 0 1) := integrable_const _
  have j1 := i1.const_mul a1
  have j2 := i2.const_mul a2
  have j3 := i3.const_mul a3
  have j4 := i4.const_mul a4
  have k1 : Integrable (fun z : ℝ => a0 + a1 * z) (gaussianReal 0 1) := j0.add j1
  have k2 : Integrable (fun z : ℝ => a0 + a1 * z + a2 * z ^ 2) (gaussianReal 0 1) := k1.add j2
  have k3 : Integrable (fun z : ℝ => a0 + a1 * z + a2 * z ^ 2 + a3 * z ^ 3) (gaussianReal 0 1) :=
    k2.add j3
  rw [integral_add k3 j4, integral_add k2 j3, integral_add k1 j2, integral_add j0 j1,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, h1, h2, h3, h4]
  simp
  ring

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
