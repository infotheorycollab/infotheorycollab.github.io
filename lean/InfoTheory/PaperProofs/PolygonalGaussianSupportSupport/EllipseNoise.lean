import InfoTheory.PaperProofs.PolygonalGaussianSupportSupport.Planar

/-!
# Standard Gaussian noise on `ℝ` and on `ℝ^d`

Two further instances of `Noise`: the line, with law `gaussianReal 0 1`, and the Euclidean space
`EuclideanSpace ℝ (Fin d)`, with Mathlib's `stdGaussian`, which is the law of `d` independent
standard Gaussian coordinates (`eu_law`).
-/

open Filter Topology Metric Set MeasureTheory InformationTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace InfoTheory.PaperProofs.PolygonalGaussianSupport

lemma ga_id_int : Integrable (fun x : ℝ => x) ga :=
  (memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl

lemma ga_id : ∫ x, x ∂ga = 0 := by simpa using integral_id_gaussianReal (μ := 0) (v := 1)

/-- Standard Gaussian noise on the line. -/
noncomputable def ln : Noise ℝ where
  γ := ga
  ip := ContinuousLinearMap.mul ℝ ℝ
  prob := inferInstance
  symm x y := by simp [mul_comm]
  pos x hx := by simpa using hx
  shift s := by simpa using ga_shift s
  mean s := by
    simp only [ContinuousLinearMap.mul_apply']
    rw [integral_const_mul, ga_id, mul_zero]
  moment R := by simpa only [Real.norm_eq_abs] using ga_moment R
  char L := by rw [IsGaussian.charFunDual_eq]; exact Complex.exp_ne_zero _

/-- The signal space `ℝ^d`. -/
abbrev Eu (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

lemma eu_moment (R : ℝ) : Integrable (fun y : Eu d => Real.exp (R * ‖y‖)) (stdGaussian (Eu d)) := by
  obtain ⟨C, hC, h⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian (Eu d))
  refine (h.const_mul (Real.exp (R ^ 2 / (4 * C)))).mono' (by fun_prop)
    (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h1 : R ^ 2 / (4 * C) + C * ‖y‖ ^ 2 - R * ‖y‖ = (R - 2 * C * ‖y‖) ^ 2 / (4 * C) := by
    field_simp; ring
  have h2 : 0 ≤ (R - 2 * C * ‖y‖) ^ 2 / (4 * C) := by positivity
  linarith

/-- The noise law is that of `d` independent standard Gaussian variables. -/
lemma eu_law : stdGaussian (Eu d) =
    (Measure.pi fun _ : Fin d => gaussianReal 0 1).map (WithLp.toLp 2) :=
  map_pi_eq_stdGaussian.symm

lemma ga_cexp (z : ℂ) : ∫ y, Complex.exp (z * (y : ℂ)) ∂ga = Complex.exp (z ^ 2 / 2) := by
  have h := complexMGF_gaussianReal (p := ga) (X := id) (μ := 0) (v := 1) ⟨by fun_prop, by simp⟩ z
  simpa [complexMGF] using h

/-- Joint exponential moments of the noise. -/
lemma eu_cexp (z : Fin d → ℂ) : ∫ y : Eu d, Complex.exp (∑ i, z i * (y i : ℂ)) ∂(stdGaussian (Eu d)) =
    Complex.exp ((∑ i, z i ^ 2) / 2) := by
  rw [eu_law, integral_map (by fun_prop) (by fun_prop)]
  simp only [Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (f := fun i (x : ℝ) => Complex.exp (z i * (x : ℂ)))]
  simp only [ga_cexp, ← Complex.exp_sum, Finset.sum_div]

lemma eu_dens_int (s : Eu d) :
    Integrable (fun y : Eu d => Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2)) (stdGaussian (Eu d)) := by
  refine (eu_moment ‖s‖).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  refine Real.exp_le_exp.mpr ?_
  have := real_inner_le_norm s y
  have : 0 ≤ ⟪s, s⟫ := real_inner_self_nonneg
  linarith

/-- Translates of the noise law. -/
lemma eu_shift (s : Eu d) : (stdGaussian (Eu d)).map (s + ·) =
    (stdGaussian (Eu d)).withDensity fun y => ENNReal.ofReal (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2)) := by
  have hm : Measurable fun y : Eu d => ENNReal.ofReal (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2)) := by fun_prop
  haveI : IsFiniteMeasure ((stdGaussian (Eu d)).withDensity
      fun y => ENNReal.ofReal (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2))) :=
    isFiniteMeasure_withDensity_ofReal (eu_dens_int s).2
  refine Measure.ext_of_charFun (E := Eu d) ?_
  funext t
  have h1 : charFun ((stdGaussian (Eu d)).map (s + ·)) t =
      ∫ y : Eu d, Complex.exp (⟪s + y, t⟫ * Complex.I) ∂(stdGaussian (Eu d)) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have h2 : charFun ((stdGaussian (Eu d)).withDensity
      fun y => ENNReal.ofReal (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2))) t =
      ∫ y : Eu d, (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2) : ℂ) * Complex.exp (⟪y, t⟫ * Complex.I)
        ∂(stdGaussian (Eu d)) := by
    rw [charFun_apply, integral_withDensity_eq_integral_toReal_smul hm
      (Eventually.of_forall fun y => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only
    rw [ENNReal.toReal_ofReal (Real.exp_nonneg _), Complex.real_smul]
  have e1 : ∀ y : Eu d, Complex.exp (⟪s + y, t⟫ * Complex.I) =
      Complex.exp (⟪s, t⟫ * Complex.I) * Complex.exp (∑ i, (t i * Complex.I) * (y i : ℂ)) := by
    intro y
    rw [← Complex.exp_add, inner_add_left]
    congr 1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [add_mul, Finset.sum_mul (f := fun i => (t i : ℂ) * (y i : ℂ))]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have e2 : ∀ y : Eu d, (Real.exp (⟪s, y⟫ - ⟪s, s⟫ / 2) : ℂ) * Complex.exp (⟪y, t⟫ * Complex.I) =
      Complex.exp (-(⟪s, s⟫ : ℝ) / 2) *
        Complex.exp (∑ i, ((s i : ℂ) + t i * Complex.I) * (y i : ℂ)) := by
    intro y
    rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have a1 : ((⟪s, y⟫ : ℝ) : ℂ) = ∑ i, (s i : ℂ) * (y i : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      exact Finset.sum_congr rfl fun i _ => by ring
    have a2 : ((⟪y, t⟫ : ℝ) : ℂ) * Complex.I = ∑ i, (t i * Complex.I) * (y i : ℂ) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    simp only [add_mul, Finset.sum_add_distrib]
    rw [Complex.ofReal_sub, a1, a2]
    push_cast
    ring
  rw [h1, h2]
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, eu_cexp, eu_cexp, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  push_cast
  simp only [neg_div, Finset.sum_mul, Finset.sum_div, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring_nf

/-- **Standard Gaussian noise `Z ~ N(0, I_d)`.** -/
noncomputable def eu (d : ℕ) : Noise (Eu d) where
  γ := stdGaussian (Eu d)
  ip := innerSL ℝ
  prob := inferInstance
  symm x y := by simp only [innerSL_apply_apply ℝ]; exact real_inner_comm y x
  pos x hx := by simp only [innerSL_apply_apply ℝ]; exact real_inner_self_pos.mpr hx
  shift s := by simpa only [innerSL_apply_apply ℝ] using eu_shift s
  mean s := integral_strongDual_stdGaussian (innerSL ℝ s)
  moment R := eu_moment R
  char L := by rw [IsGaussian.charFunDual_eq]; exact Complex.exp_ne_zero _

@[simp] lemma eu_ip (x y : Eu d) : (eu d).ip x y = ⟪x, y⟫ := innerSL_apply_apply ℝ x y

@[simp] lemma eu_γ : (eu d).γ = stdGaussian (Eu d) := rfl

/-- Coordinates of the noise are standard Gaussian. -/
lemma eu_coord (j : Fin d) : (stdGaussian (Eu d)).map (fun z => z j) = ga := by
  rw [eu_law, Measure.map_map (by fun_prop) (by fun_prop)]
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) j).map_eq

end InfoTheory.PaperProofs.PolygonalGaussianSupport
