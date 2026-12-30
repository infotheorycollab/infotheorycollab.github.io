import InfoTheory.PaperProofs.GaussianErasureFadingDispersionSupport.OneUse

/-! # Mean and variance of the information density, and the two shape statistics -/

namespace InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal BigOperators

variable {μH : Measure ℝ} [IsProbabilityMeasure μH]

/-- `c'` is a measurable minorant of the conditional capacity with third moment at most `κ`. -/
structure IsTrunc (μH : Measure ℝ) (P : ℝ) (c' : ℝ → ℝ) (κ : ℝ) : Prop where
  meas : Measurable c'
  nonneg : ∀ h, 0 ≤ c' h
  le : ∀ h, c' h ≤ cfun P h
  int3 : Integrable (fun h => c' h ^ 3) μH
  bound : ∫ h, c' h ^ 3 ∂μH ≤ κ

lemma IsTrunc.int1 {P κ : ℝ} {c' : ℝ → ℝ} (h : IsTrunc μH P c' κ) : Integrable c' μH := by
  refine (h.int3.add (integrable_const 1)).mono' h.meas.aestronglyMeasurable (.of_forall fun x => ?_)
  have h0 := h.nonneg x
  rw [Real.norm_of_nonneg h0]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (c' x - 1), mul_nonneg h0 (sq_nonneg (c' x - 1))]

lemma IsTrunc.int2 {P κ : ℝ} {c' : ℝ → ℝ} (h : IsTrunc μH P c' κ) :
    Integrable (fun x => c' x ^ 2) μH := by
  refine (h.int3.add (integrable_const 1)).mono' (h.meas.pow_const 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  have h0 := h.nonneg x
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (c' x - 1), mul_nonneg h0 (sq_nonneg (c' x - 1))]

/-! ### Constants of the gain law -/

noncomputable def bbar (μH : Measure ℝ) (P : ℝ) : ℝ := ∫ h, bfun P h ∂μH
noncomputable def bsq (μH : Measure ℝ) (P : ℝ) : ℝ := ∫ h, bfun P h ^ 2 ∂μH
/-- Coefficient of `x ^ 4` in the one-use variance: the variance of `b(H)`. -/
noncomputable def afour (μH : Measure ℝ) (P : ℝ) : ℝ := bsq μH P - bbar μH P ^ 2
/-- The dispersion obtained with `c'` in place of `c`. -/
noncomputable def disp (μH : Measure ℝ) (P : ℝ) (c' : ℝ → ℝ) : ℝ :=
  (∫ h, c' h ^ 2 ∂μH) - (∫ h, c' h ∂μH) ^ 2 + 2 * P * bbar μH P - 2 * P ^ 2 * bbar μH P ^ 2
/-- Coefficient of `x ^ 2 - P` in the one-use variance. -/
noncomputable def atwo (μH : Measure ℝ) (P : ℝ) (c' : ℝ → ℝ) : ℝ :=
  2 * ((∫ h, c' h * bfun P h ∂μH) - (∫ h, c' h ∂μH) * bbar μH P) +
    (2 * bbar μH P - 4 * P * bsq μH P) - 2 * P * afour μH P

section
variable {P : ℝ} (hP : 0 < P)
include hP

lemma integrable_bfun : Integrable (bfun P) μH :=
  .of_bound (measurable_bfun P).aestronglyMeasurable (1 / (2 * P)) (.of_forall fun h => by
    rw [Real.norm_of_nonneg (bfun_nonneg hP h)]; exact bfun_le hP h)

lemma integrable_bfun_sq : Integrable (fun h => bfun P h ^ 2) μH :=
  .of_bound ((measurable_bfun P).pow_const 2).aestronglyMeasurable ((1 / (2 * P)) ^ 2)
    (.of_forall fun h => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (bfun_nonneg hP h) (bfun_le hP h) 2)

lemma P_mul_bbar_le : P * bbar μH P ≤ 1 / 2 := by
  rw [bbar, ← integral_const_mul]
  have := integral_mono (μ := μH) ((integrable_bfun hP).const_mul P) (integrable_const (1 / 2))
    fun h => P_mul_bfun_le hP h
  simpa using this

lemma bbar_pos (hH : μH {0} < 1) : 0 < bbar μH P := by
  rw [bbar, integral_pos_iff_support_of_nonneg (fun h => bfun_nonneg hP h) (integrable_bfun hP)]
  have hs : Function.support (bfun P) = {0}ᶜ := by
    ext h
    simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff, bfun]
    have : 2 * (1 + P * h ^ 2) ≠ 0 := by positivity
    simp [this]
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  exact tsub_pos_of_lt hH

lemma bsq_pos (hH : μH {0} < 1) : 0 < bsq μH P := by
  rw [bsq, integral_pos_iff_support_of_nonneg (fun h => sq_nonneg _) (integrable_bfun_sq hP)]
  have hs : Function.support (fun h => bfun P h ^ 2) = {0}ᶜ := by
    ext h
    simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff, bfun]
    have : 2 * (1 + P * h ^ 2) ≠ 0 := by positivity
    simp [this]
  rw [hs, prob_compl_eq_one_sub (measurableSet_singleton 0)]
  exact tsub_pos_of_lt hH

lemma sq_integral_le {f : ℝ → ℝ} (hf : Integrable f μH) (hf2 : Integrable (fun h => f h ^ 2) μH) :
    (∫ h, f h ∂μH) ^ 2 ≤ ∫ h, f h ^ 2 ∂μH := by
  set m := ∫ h, f h ∂μH
  have h := integral_nonneg (μ := μH) (f := fun h => (f h - m) ^ 2) fun h => sq_nonneg _
  have e : ∀ h, (f h - m) ^ 2 = f h ^ 2 - 2 * m * f h + m ^ 2 := fun h => by ring
  simp_rw [e] at h
  have k1 : Integrable (fun h => f h ^ 2 - 2 * m * f h) μH := hf2.sub (hf.const_mul _)
  rw [integral_add k1 (integrable_const _),
    integral_sub hf2 (hf.const_mul _), integral_const_mul] at h
  simp only [integral_const, probReal_univ, one_smul] at h
  change 0 ≤ _ - 2 * m * m + m ^ 2 at h
  linarith

lemma afour_nonneg : 0 ≤ afour μH P :=
  sub_nonneg.2 (sq_integral_le hP (integrable_bfun hP) (integrable_bfun_sq hP))

lemma afour_le : afour μH P ≤ (1 / (2 * P)) ^ 2 := by
  have : bsq μH P ≤ (1 / (2 * P)) ^ 2 := by
    have := integral_mono (μ := μH) (integrable_bfun_sq hP) (integrable_const ((1 / (2 * P)) ^ 2))
      fun h => pow_le_pow_left₀ (bfun_nonneg hP h) (bfun_le hP h) 2
    simpa [bsq] using this
  rw [afour]; nlinarith [sq_nonneg (bbar μH P)]

lemma disp_lower {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) :
    P * bbar μH P ≤ disp μH P c' := by
  have h1 := sq_integral_le hP hc.int1 hc.int2
  have h2 := P_mul_bbar_le (μH := μH) hP
  have h3 : 0 ≤ P * bbar μH P :=
    mul_nonneg hP.le (integral_nonneg fun h => bfun_nonneg hP h)
  rw [disp]
  nlinarith

lemma gainRatio (h : ℝ) : h ^ 2 / sfun P h ^ 2 = 2 * bfun P h - 4 * P * bfun P h ^ 2 := by
  have := (sfun_pos hP h).ne'
  unfold bfun sfun at *; field_simp; ring

lemma gainRatio_le (h : ℝ) : h ^ 2 / sfun P h ≤ 1 / P := by
  rw [div_le_div_iff₀ (sfun_pos hP h) hP]; unfold sfun; nlinarith

/-- Pointwise bound on the information density at the received symbol. -/
lemma abs_idens_le {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) (o : ℝ × ℝ) :
    |idens P c' x (receive x o)| ≤ c' o.1 + (1 / P + 1) * (1 + x ^ 2) * (1 + o.2 ^ 2) := by
  obtain ⟨h, z⟩ := o
  rw [idens_receive hP]
  simp only
  have hs := sfun_pos hP h
  have hb0 := bfun_nonneg hP h
  have hb1 := P_mul_bfun_le hP h
  have hPi : 0 < 1 / P := by positivity
  have hbP : bfun P h ≤ 1 / P * (1 / 2) := by
    calc bfun P h ≤ 1 / (2 * P) := bfun_le hP h
      _ = _ := by field_simp
  have hq : (h * x / sfun P h) ^ 2 ≤ 1 / P * x ^ 2 := by
    have h1 : (h * x / sfun P h) ^ 2 = h ^ 2 / sfun P h * (1 / sfun P h) * x ^ 2 := by
      field_simp
    have h2 : 1 / sfun P h ≤ 1 := by
      rw [div_le_one hs]; exact one_le_sfun hP h
    have h3 : 0 ≤ h ^ 2 / sfun P h := by positivity
    rw [h1]
    have := mul_le_mul (gainRatio_le hP h) h2 (by positivity) hPi.le
    rw [mul_one] at this
    exact mul_le_mul_of_nonneg_right this (sq_nonneg x)
  have e1 : |bfun P h * (x ^ 2 - P)| ≤ 1 / P * (1 / 2) * x ^ 2 + 1 / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x, mul_nonneg hb0 (sq_nonneg x)]
  have e2 : |h * x / sfun P h * z| ≤ (1 / P * x ^ 2 + z ^ 2) / 2 := by
    rw [abs_le]; constructor <;>
      nlinarith [sq_nonneg (h * x / sfun P h - z), sq_nonneg (h * x / sfun P h + z)]
  have hPb0 : 0 ≤ P * bfun P h := mul_nonneg hP.le hb0
  have e3 : |-(P * bfun P h) * (z ^ 2 - 1)| ≤ (z ^ 2 + 1) / 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg z, mul_nonneg hPb0 (sq_nonneg z)]
  have e0 := hc.nonneg h
  have t1 := abs_add_le (c' h + bfun P h * (x ^ 2 - P))
    (h * x / sfun P h * z + -(P * bfun P h) * (z ^ 2 - 1))
  have t2 := abs_add_le (c' h) (bfun P h * (x ^ 2 - P))
  have t3 := abs_add_le (h * x / sfun P h * z) (-(P * bfun P h) * (z ^ 2 - 1))
  rw [abs_of_nonneg e0] at t2
  have key : 1 / P * x ^ 2 + 1 + z ^ 2 ≤ (1 / P + 1) * (1 + x ^ 2) * (1 + z ^ 2) := by
    have h1 : 0 ≤ 1 / P * z ^ 2 := by positivity
    have h2 : 0 ≤ 1 / P * (x ^ 2 * z ^ 2) := by positivity
    have h3 : 0 ≤ x ^ 2 * z ^ 2 := by positivity
    nlinarith [sq_nonneg x, sq_nonneg z]
  linarith

lemma measurable_idens_receive {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    Measurable (fun o => idens P c' x (receive x o)) :=
  (measurable_idens P hc.meas x).comp (measurable_receive x)

lemma integrable_idens {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    Integrable (fun o => idens P c' x (receive x o)) (useLaw μH) := by
  have h1 := integrable_mul_gm hc.int1 0
  have h2 := integrable_mul_gm (μH := μH) (integrable_const ((1 / P + 1) * (1 + x ^ 2))) 1
  refine (h1.add h2).mono' (measurable_idens_receive hP hc x).aestronglyMeasurable
    (.of_forall fun o => ?_)
  simpa using abs_idens_le hP hc x o

lemma integrable_idens_sq {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    Integrable (fun o => idens P c' x (receive x o) ^ 2) (useLaw μH) := by
  have h1 := (integrable_mul_gm hc.int2 0).const_mul 2
  have h2 := integrable_mul_gm (μH := μH)
    (integrable_const (2 * ((1 / P + 1) * (1 + x ^ 2)) ^ 2)) 2
  refine (h1.add h2).mono' ((measurable_idens_receive hP hc x).pow_const 2).aestronglyMeasurable
    (.of_forall fun o => ?_)
  have h := abs_idens_le hP hc x o
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
  have h' := pow_le_pow_left₀ (abs_nonneg _) h 2
  simp only [Pi.add_apply, pow_zero, mul_one]
  nlinarith [sq_nonneg (c' o.1 - (1 / P + 1) * (1 + x ^ 2) * (1 + o.2 ^ 2))]

/-- Mean of the information density: energy enters only through `x ^ 2 - P`. -/
lemma mean_idens {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    ∫ o, idens P c' x (receive x o) ∂useLaw μH =
      (∫ h, c' h ∂μH) + bbar μH P * (x ^ 2 - P) := by
  rw [useLaw, integral_prod _ (integrable_idens hP hc x)]
  have : ∀ h, ∫ z, idens P c' x (receive x (h, z)) ∂gaussianReal 0 1 =
      c' h + bfun P h * (x ^ 2 - P) := fun h => by
    have := integral_quartic (c' h + bfun P h * (x ^ 2 - P) + P * bfun P h) (h * x / sfun P h)
      (-(P * bfun P h)) 0 0
    rw [show c' h + bfun P h * (x ^ 2 - P) = c' h + bfun P h * (x ^ 2 - P) + P * bfun P h +
      -(P * bfun P h) + 3 * 0 by ring, ← this]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [idens_receive hP]; ring
  simp_rw [this]
  rw [integral_add hc.int1 ((integrable_bfun hP).mul_const _), integral_mul_const, bbar]

lemma secondMoment_idens {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    ∫ o, idens P c' x (receive x o) ^ 2 ∂useLaw μH =
      (∫ h, c' h ^ 2 ∂μH) + 2 * (x ^ 2 - P) * (∫ h, c' h * bfun P h ∂μH) +
        (x ^ 2 - P) ^ 2 * bsq μH P + x ^ 2 * (2 * bbar μH P - 4 * P * bsq μH P) +
        2 * P ^ 2 * bsq μH P := by
  rw [useLaw, integral_prod _ (integrable_idens_sq hP hc x)]
  have : ∀ h, ∫ z, idens P c' x (receive x (h, z)) ^ 2 ∂gaussianReal 0 1 =
      c' h ^ 2 + (2 * (x ^ 2 - P)) * (c' h * bfun P h) + (x ^ 2 - P) ^ 2 * bfun P h ^ 2 +
        x ^ 2 * (2 * bfun P h - 4 * P * bfun P h ^ 2) + 2 * P ^ 2 * bfun P h ^ 2 := fun h => by
    set m := c' h + bfun P h * (x ^ 2 - P) with hm
    set a := h * x / sfun P h with ha
    set d := -(P * bfun P h) with hd
    have ha2 : a ^ 2 = x ^ 2 * (2 * bfun P h - 4 * P * bfun P h ^ 2) := by
      rw [← gainRatio hP h, ha]; ring
    have := integral_quartic ((m - d) ^ 2) (2 * (m - d) * a) (a ^ 2 + 2 * (m - d) * d)
      (2 * a * d) (d ^ 2)
    calc _ = ∫ z, ((m - d) ^ 2 + 2 * (m - d) * a * z + (a ^ 2 + 2 * (m - d) * d) * z ^ 2 +
          2 * a * d * z ^ 3 + d ^ 2 * z ^ 4) ∂gaussianReal 0 1 := by
          refine integral_congr_ae (.of_forall fun z => ?_)
          simp only [idens_receive hP]
          rw [← hm, ← ha, ← hd]; ring
      _ = m ^ 2 + a ^ 2 + 2 * d ^ 2 := by rw [this]; ring
      _ = _ := by rw [ha2, hm, hd]; ring
  simp_rw [this]
  have i1 := hc.int2
  have i3 := integrable_bfun_sq (μH := μH) hP
  have i4 := integrable_bfun (μH := μH) hP
  have i2 : Integrable (fun h => c' h * bfun P h) μH :=
    hc.int1.mul_bdd (c := 1 / (2 * P)) (measurable_bfun P).aestronglyMeasurable
      (.of_forall fun h => by
        rw [Real.norm_of_nonneg (bfun_nonneg hP h)]; exact bfun_le hP h)
  have i5 : Integrable (fun h => 2 * bfun P h - 4 * P * bfun P h ^ 2) μH :=
    (i4.const_mul _).sub (i3.const_mul _)
  have k1 : Integrable (fun h => c' h ^ 2 + (2 * (x ^ 2 - P)) * (c' h * bfun P h)) μH :=
    i1.add (i2.const_mul _)
  have k2 : Integrable (fun h => c' h ^ 2 + (2 * (x ^ 2 - P)) * (c' h * bfun P h) +
      (x ^ 2 - P) ^ 2 * bfun P h ^ 2) μH := k1.add (i3.const_mul _)
  have k3 : Integrable (fun h => c' h ^ 2 + (2 * (x ^ 2 - P)) * (c' h * bfun P h) +
      (x ^ 2 - P) ^ 2 * bfun P h ^ 2 + x ^ 2 * (2 * bfun P h - 4 * P * bfun P h ^ 2)) μH :=
    k2.add (i5.const_mul _)
  rw [integral_add k3 (i3.const_mul _), integral_add k2 (i5.const_mul _),
    integral_add k1 (i3.const_mul _), integral_add i1 (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_sub (i4.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul]
  rfl

lemma memLp_idens {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    MemLp (fun o => idens P c' x (receive x o)) 2 (useLaw μH) :=
  (memLp_two_iff_integrable_sq (measurable_idens_receive hP hc x).aestronglyMeasurable).2
    (integrable_idens_sq hP hc x)

/-- **One-use variance.**  It is an affine function of `x ^ 2 - P` and `x ^ 4 - 3 P ^ 2`; its
Gaussian average is `disp`. -/
theorem variance_idens {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    Var[fun o => idens P c' x (receive x o); useLaw μH] =
      disp μH P c' + atwo μH P c' * (x ^ 2 - P) + afour μH P * (x ^ 4 - 3 * P ^ 2) := by
  rw [variance_eq_sub (memLp_idens hP hc x)]
  have h := secondMoment_idens hP hc x
  simp only [Pi.pow_apply]
  rw [h, mean_idens hP hc x, disp, atwo, afour]
  ring

lemma variance_idens_lower {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (x : ℝ) :
    2 * P ^ 2 * bsq μH P ≤ Var[fun o => idens P c' x (receive x o); useLaw μH] := by
  rw [variance_eq_sub (memLp_idens hP hc x)]
  have h := secondMoment_idens hP hc x
  simp only [Pi.pow_apply]
  rw [h, mean_idens hP hc x]
  have i1 := hc.int2
  have i3 := integrable_bfun_sq (μH := μH) hP
  have i4 := integrable_bfun (μH := μH) hP
  have i2 : Integrable (fun h => c' h * bfun P h) μH :=
    hc.int1.mul_bdd (c := 1 / (2 * P)) (measurable_bfun P).aestronglyMeasurable
      (.of_forall fun h => by
        rw [Real.norm_of_nonneg (bfun_nonneg hP h)]; exact bfun_le hP h)
  have e : ∀ h, (c' h + bfun P h * (x ^ 2 - P)) ^ 2 =
      c' h ^ 2 + 2 * (x ^ 2 - P) * (c' h * bfun P h) + (x ^ 2 - P) ^ 2 * bfun P h ^ 2 :=
    fun h => by ring
  have hs := sq_integral_le (μH := μH) hP (f := fun h => c' h + bfun P h * (x ^ 2 - P))
    (hc.int1.add (i4.mul_const _)) (by
      simp_rw [e]; exact (i1.add (i2.const_mul _)).add (i3.const_mul _))
  simp_rw [e] at hs
  have k1 : Integrable (fun h => c' h ^ 2 + 2 * (x ^ 2 - P) * (c' h * bfun P h)) μH :=
    i1.add (i2.const_mul _)
  rw [integral_add hc.int1 (i4.mul_const _), integral_mul_const,
    integral_add k1 (i3.const_mul _), integral_add i1 (i2.const_mul _),
    integral_const_mul, integral_const_mul] at hs
  have hh : 0 ≤ 2 * bbar μH P - 4 * P * bsq μH P := by
    have : 0 ≤ ∫ h, (2 * bfun P h - 4 * P * bfun P h ^ 2) ∂μH :=
      integral_nonneg fun h => by rw [← gainRatio hP h]; positivity
    rwa [integral_sub (i4.const_mul _) (i3.const_mul _), integral_const_mul,
      integral_const_mul] at this
  change ((∫ h, c' h ∂μH) + bbar μH P * _) ^ 2 ≤ _ + (x ^ 2 - P) ^ 2 * bsq μH P at hs
  nlinarith [mul_nonneg (sq_nonneg x) hh]

lemma abs_atwo_le {κ : ℝ} {c' : ℝ → ℝ} (hc : IsTrunc μH P c' κ) (hci : Integrable (cfun P) μH) :
    |atwo μH P c'| ≤ 2 * (∫ h, cfun P h ∂μH) / P + 3 / P := by
  set b := bbar μH P
  set C := ∫ h, cfun P h ∂μH
  have hb0 : 0 ≤ b := integral_nonneg fun h => bfun_nonneg hP h
  have hbP : P * b ≤ 1 / 2 := P_mul_bbar_le hP
  have hb : b ≤ 1 / (2 * P) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hC1 : ∫ h, c' h ∂μH ≤ C := integral_mono hc.int1 hci hc.le
  have hC0 : 0 ≤ ∫ h, c' h ∂μH := integral_nonneg hc.nonneg
  have i2 : Integrable (fun h => c' h * bfun P h) μH :=
    hc.int1.mul_bdd (c := 1 / (2 * P)) (measurable_bfun P).aestronglyMeasurable
      (.of_forall fun h => by
        rw [Real.norm_of_nonneg (bfun_nonneg hP h)]; exact bfun_le hP h)
  have hcb0 : 0 ≤ ∫ h, c' h * bfun P h ∂μH :=
    integral_nonneg fun h => mul_nonneg (hc.nonneg h) (bfun_nonneg hP h)
  have hcb1 : ∫ h, c' h * bfun P h ∂μH ≤ C * (1 / (2 * P)) := by
    refine (integral_mono i2 (hc.int1.mul_const (1 / (2 * P))) fun h =>
      mul_le_mul_of_nonneg_left (bfun_le hP h) (hc.nonneg h)).trans ?_
    rw [integral_mul_const]
    gcongr
  have hbs0 : 0 ≤ bsq μH P := integral_nonneg fun h => sq_nonneg _
  have hPbs : P * bsq μH P ≤ b / 2 := by
    have h1 : P * bsq μH P = ∫ h, P * bfun P h ^ 2 ∂μH := (integral_const_mul _ _).symm
    have h2 : b / 2 = ∫ h, bfun P h * (1 / 2) ∂μH := by
      rw [integral_mul_const]; show b / 2 = b * (1 / 2); ring
    rw [h1, h2]
    exact integral_mono ((integrable_bfun_sq hP).const_mul _) ((integrable_bfun hP).mul_const _)
      fun h => by
        have := P_mul_bfun_le hP h
        have h0 := bfun_nonneg hP h
        nlinarith
  have ha0 := afour_nonneg (μH := μH) hP
  have hPa : P * afour μH P ≤ b / 2 := by
    have : P * afour μH P ≤ P * bsq μH P := by
      rw [afour]; nlinarith [mul_nonneg hP.le (sq_nonneg (bbar μH P))]
    linarith
  have hCb0 : 0 ≤ (∫ h, c' h ∂μH) * b := mul_nonneg hC0 hb0
  have hCb1 : (∫ h, c' h ∂μH) * b ≤ C * (1 / (2 * P)) :=
    mul_le_mul hC1 hb hb0 (hC0.trans hC1)
  have r1 : C * (1 / (2 * P)) = C / P / 2 := by field_simp
  have r2 : (1 : ℝ) / (2 * P) = 1 / P / 2 := by field_simp
  rw [r1] at hcb1 hCb1
  rw [r2] at hb
  have r3 : 3 / P = 3 * (1 / P) := by ring
  have r4 : 2 * C / P = 2 * (C / P) := by ring
  have hPi : 0 < 1 / P := by positivity
  have hPbs0 : 0 ≤ P * bsq μH P := mul_nonneg hP.le hbs0
  have hPa0 : 0 ≤ P * afour μH P := mul_nonneg hP.le ha0
  rw [atwo, r3, r4, abs_le]
  constructor <;> nlinarith

end

end InfoTheory.PaperProofs.GaussianErasureFadingDispersion.Fading
