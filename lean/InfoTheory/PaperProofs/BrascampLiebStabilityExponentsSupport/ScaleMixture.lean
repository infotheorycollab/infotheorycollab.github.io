import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.Geometric
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.GLInvariance
import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.TwoScale

/-! # The two-scale Gaussian mixture `X_ε = R_ε G` -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- The dilation by `ρ ≠ 0` as a linear equivalence. -/
def dilation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (ρ : ℝ) (h : ρ ≠ 0) : V ≃L[ℝ] V :=
  (LinearEquiv.smulOfNeZero ℝ V ρ h).toContinuousLinearEquiv

@[simp] theorem dilation_apply (ρ : ℝ) (h : ρ ≠ 0) (x : V) : dilation V ρ h x = ρ • x := rfl

variable (V) in
/-- The centered Gaussian law with covariance `ρ² I`, i.e. the law of `ρ G`. -/
def scaleGauss (ρ : ℝ) : Measure V := (stdGaussian V).map (fun x => ρ • x)

instance (ρ : ℝ) : IsProbabilityMeasure (scaleGauss V ρ) := isProb_map _ (by fun_prop)

theorem volume_map_dilation {ρ : ℝ} (h : 0 < ρ) :
    (volume : Measure V).map (dilation V ρ h.ne') =
      ENNReal.ofReal ((ρ ^ finrank ℝ V)⁻¹) • (volume : Measure V) := by
  have := Measure.map_addHaar_smul (volume : Measure V) h.ne'
  rw [abs_of_pos (by positivity)] at this
  exact this

theorem integral_inner_mul_stdGaussian (x y : V) :
    ∫ u, ⟪x, u⟫ * ⟪y, u⟫ ∂(stdGaussian V) = ⟪x, y⟫ := by
  have h := covarianceBilin_apply (μ := stdGaussian V) IsGaussian.memLp_two_id x y
  rw [covarianceBilin_stdGaussian] at h
  simp only [id_eq, integral_id_stdGaussian, sub_zero] at h
  exact h.symm

theorem integrable_inner_mul {μ : Measure V} (hsq : Integrable (fun x => ‖x‖ ^ 2) μ) (x y : V) :
    Integrable (fun u => ⟪x, u⟫ * ⟪y, u⟫) μ := by
  refine (hsq.const_mul (‖x‖ * ‖y‖)).mono' (by fun_prop) (ae_of_all _ fun u => ?_)
  rw [norm_mul]
  calc ‖⟪x, u⟫‖ * ‖⟪y, u⟫‖ ≤ (‖x‖ * ‖u‖) * (‖y‖ * ‖u‖) :=
        mul_le_mul (norm_inner_le_norm x u) (norm_inner_le_norm y u) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem integral_sq_stdGaussian : ∫ x, ‖x‖ ^ 2 ∂(stdGaussian V) = finrank ℝ V := by
  have h : ∀ x : V, ‖x‖ ^ 2 = ∑ i, ⟪stdOrthonormalBasis ℝ V i, x⟫ * ⟪stdOrthonormalBasis ℝ V i, x⟫ := by
    intro x
    rw [← (stdOrthonormalBasis ℝ V).sum_sq_inner_right]
    exact Finset.sum_congr rfl fun i _ => by rw [sq]
  simp_rw [h]
  rw [integral_finsetSum _ fun i _ => integrable_inner_mul isAdm_stdGaussian.sq _ _]
  simp_rw [integral_inner_mul_stdGaussian]
  simp

theorem isAdm_scaleGauss {ρ : ℝ} (h : 0 < ρ) : IsAdm (scaleGauss V ρ) :=
  (isAdm_stdGaussian.map_equiv (dilation V ρ h.ne') (by positivity) (volume_map_dilation h)).1

theorem integral_sq_scaleGauss (ρ : ℝ) :
    ∫ x, ‖x‖ ^ 2 ∂(scaleGauss V ρ) = ρ ^ 2 * finrank ℝ V := by
  unfold scaleGauss
  rw [integral_map (by fun_prop) (by fun_prop)]
  simp_rw [norm_smul, mul_pow, norm_eq_abs, sq_abs]
  rw [integral_const_mul, integral_sq_stdGaussian]

/-- `D(ρ G ‖ G) = n ((ρ² - 1)/2 - log ρ)`. -/
theorem gkl_scaleGauss {ρ : ℝ} (h : 0 < ρ) :
    gkl (scaleGauss V ρ) = finrank ℝ V * ((ρ ^ 2 - 1) / 2 - log ρ) := by
  have h1 := (isAdm_stdGaussian (V := V)).map_equiv (dilation V ρ h.ne') (by positivity)
    (volume_map_dilation h)
  have h2 := h1.1.dEnt_eq
  have h3 := (isAdm_stdGaussian (V := V)).dEnt_eq
  have h4 : (stdGaussian V).map (dilation V ρ h.ne') = scaleGauss V ρ := rfl
  rw [h1.2, h4, integral_sq_scaleGauss, h3, integral_sq_stdGaussian, klDiv_self, log_inv,
    log_pow] at h2
  simp only [ENNReal.toReal_zero, sub_zero] at h2
  unfold gkl
  linarith

/-- Coisometric images of `ρ G` are again `ρ G`. -/
theorem scaleGauss_map_coisometry (P : V →L[ℝ] W)
    (hP : P ∘L (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ W) (ρ : ℝ) :
    (scaleGauss V ρ).map P = scaleGauss W ρ := by
  unfold scaleGauss
  rw [← stdGaussian_map_coisometry P hP, Measure.map_map P.measurable (by fun_prop),
    Measure.map_map (by fun_prop) P.measurable]
  congr 1
  ext x
  simp

theorem broadScale_pos {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) : 0 < broadScale ε := by
  have h := twoScale_variance h0 h1
  have h2 : 0 ≤ broadScale ε := Real.sqrt_nonneg _
  rcases h2.eq_or_lt with h3 | h3
  · rw [← h3] at h; nlinarith [mul_pos h0 h0]
  · exact h3

variable (V) in
/-- The law of `X_ε = R_ε G`: scale `ε` with probability `1 - ε`, scale `b_ε` with
probability `ε`. -/
def twoScale (ε : ℝ) : Measure V := mix ε (scaleGauss V ε) (scaleGauss V (broadScale ε))

section TwoScale
variable {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2)
include h0 h1

theorem twoScale_prob : IsProbabilityMeasure (twoScale V ε) :=
  isProbabilityMeasure_mix _ _ h0 (by linarith)

theorem integrable_twoScale {f : V → ℝ} (h2 : Integrable f (scaleGauss V ε))
    (h3 : Integrable f (scaleGauss V (broadScale ε))) :
    Integrable f (twoScale V ε) ∧ ∫ x, f x ∂(twoScale V ε) =
      (1 - ε) * ∫ x, f x ∂(scaleGauss V ε) + ε * ∫ x, f x ∂(scaleGauss V (broadScale ε)) := by
  have a := h2.smul_measure (c := ENNReal.ofReal (1 - ε)) ENNReal.ofReal_ne_top
  have b := h3.smul_measure (c := ENNReal.ofReal ε) ENNReal.ofReal_ne_top
  refine ⟨a.add_measure b, ?_⟩
  unfold twoScale mix
  rw [integral_add_measure a b, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal h0.le, smul_eq_mul, smul_eq_mul]

theorem twoScale_map (P : V →L[ℝ] W)
    (hP : P ∘L (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ W) :
    (twoScale V ε).map P = twoScale W ε := by
  unfold twoScale
  rw [map_mix P.measurable, scaleGauss_map_coisometry P hP, scaleGauss_map_coisometry P hP]

theorem isAdm_twoScale : IsAdm (twoScale V ε) := by
  have hb := broadScale_pos h0 h1
  have := twoScale_prob (V := V) h0 h1
  refine isAdm_of_kl (integrable_twoScale h0 h1 (isAdm_scaleGauss h0).sq
    (isAdm_scaleGauss hb).sq).1 ?_
  exact (klDiv_mix _ _ _ h0 (by linarith) (isAdm_scaleGauss h0).kl_ne_top
    (isAdm_scaleGauss hb).kl_ne_top).1

/-- The label information carried by `X_ε`. -/
theorem gkl_twoScale : gkl (twoScale V ε) =
    finrank ℝ V * (-((1 - ε) * log ε + ε * log (broadScale ε))) -
      labelInfo ε (scaleGauss V ε) (scaleGauss V (broadScale ε)) := by
  have hb := broadScale_pos h0 h1
  have h := (klDiv_mix _ _ _ h0 (by linarith) (isAdm_scaleGauss (V := V) h0).kl_ne_top
    (isAdm_scaleGauss (V := V) hb).kl_ne_top).2
  have a := gkl_scaleGauss (V := V) h0
  have b := gkl_scaleGauss (V := V) hb
  unfold gkl at a b ⊢
  unfold twoScale
  rw [h, a, b]
  have hv := twoScale_variance h0 h1
  linear_combination (finrank ℝ V : ℝ) / 2 * hv

theorem integral_twoScale_id : ∫ x, x ∂(twoScale V ε) = 0 := by
  have hz : ∀ ρ : ℝ, ∫ x, x ∂(scaleGauss V ρ) = 0 := fun ρ => by
    unfold scaleGauss
    rw [integral_map (by fun_prop) (by fun_prop), integral_smul, integral_id_stdGaussian,
      smul_zero]
  have hi : ∀ ρ : ℝ, Integrable (fun x : V => x) (scaleGauss V ρ) := fun ρ => by
    unfold scaleGauss
    rw [integrable_map_measure (by fun_prop) (by fun_prop)]
    exact (IsGaussian.integrable_id (μ := stdGaussian V)).smul ρ
  unfold twoScale mix
  rw [integral_add_measure ((hi _).smul_measure ENNReal.ofReal_ne_top)
    ((hi _).smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    hz, hz, smul_zero, smul_zero, add_zero]

/-- The covariance of `X_ε` is the identity. -/
theorem integral_twoScale_inner (u v : V) :
    ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(twoScale V ε) = ⟪u, v⟫ := by
  have hb := broadScale_pos h0 h1
  have hz : ∀ ρ : ℝ, ∫ x, ⟪u, x⟫ * ⟪v, x⟫ ∂(scaleGauss V ρ) = ρ ^ 2 * ⟪u, v⟫ := fun ρ => by
    unfold scaleGauss
    rw [integral_map (by fun_prop) (by fun_prop)]
    simp_rw [real_inner_smul_right]
    rw [← integral_inner_mul_stdGaussian u v, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [(integrable_twoScale h0 h1 (integrable_inner_mul (isAdm_scaleGauss h0).sq u v)
    (integrable_inner_mul (isAdm_scaleGauss hb).sq u v)).2, hz, hz]
  linear_combination ⟪u, v⟫ * twoScale_variance h0 h1

end TwoScale

/-! ### Smooth strictly positive densities -/

/-- The law has a smooth, strictly positive Lebesgue density. -/
def HasSmoothPosDensity (μ : Measure V) : Prop :=
  ∃ f : V → ℝ, ContDiff ℝ ⊤ f ∧ (∀ x, 0 < f x) ∧
    μ = volume.withDensity fun x => ENNReal.ofReal (f x)

theorem map_equiv_withDensity (A : V ≃L[ℝ] W) {s : ℝ}
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W))
    {f : W → ℝ≥0∞} (hf : Measurable f) :
    (volume.withDensity fun x => f (A x)).map A =
      volume.withDensity fun y => ENNReal.ofReal s * f y := by
  have hm : Measurable A := A.continuous.measurable
  ext S hS
  rw [Measure.map_apply hm hS, withDensity_apply _ (hm hS), withDensity_apply _ hS,
    ← lintegral_indicator (hm hS), ← lintegral_indicator hS]
  have h := lintegral_comp_equiv A hA (S.indicator f)
  rw [← lintegral_const_mul _ (hf.indicator hS)] at h
  calc _ = ∫⁻ x, S.indicator f (A x) := lintegral_congr fun x => by
        by_cases hx : A x ∈ S
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ A ⁻¹' S from hx)]
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ A ⁻¹' S from hx)]
    _ = _ := h
    _ = _ := lintegral_congr fun y => by
        by_cases hy : y ∈ S
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, mul_zero]

theorem scaleGauss_density {ρ : ℝ} (h : 0 < ρ) : HasSmoothPosDensity (scaleGauss V ρ) := by
  refine ⟨fun y => (ρ ^ finrank ℝ V)⁻¹ * gaussPdf (ρ⁻¹ • y), ?_, fun y => ?_, ?_⟩
  · unfold gaussPdf
    refine contDiff_const.mul (contDiff_const.mul (ContDiff.exp (contDiff_const.mul ?_)))
    exact (contDiff_norm_sq ℝ).comp (contDiff_const_smul ρ⁻¹)
  · exact mul_pos (by positivity) (gaussPdf_pos _)
  · have h2 := map_equiv_withDensity (dilation V ρ h.ne') (volume_map_dilation h)
      (f := fun y => ENNReal.ofReal (gaussPdf (ρ⁻¹ • y)))
      ((measurable_gaussPdf.comp (measurable_const_smul ρ⁻¹)).ennreal_ofReal)
    have h3 : (fun x : V => ENNReal.ofReal (gaussPdf (ρ⁻¹ • (dilation V ρ h.ne' x)))) =
        fun x => ENNReal.ofReal (gaussPdf x) := by
      ext x
      rw [dilation_apply, smul_smul, inv_mul_cancel₀ h.ne', one_smul]
    rw [h3, ← stdGaussian_eq_withDensity] at h2
    change (stdGaussian V).map (dilation V ρ h.ne') = _
    rw [h2]
    congr 1
    ext y
    rw [ENNReal.ofReal_mul (by positivity)]

theorem twoScale_density {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1 / 2) :
    HasSmoothPosDensity (twoScale V ε) := by
  obtain ⟨f, hf, pf, ef⟩ := scaleGauss_density (V := V) h0
  obtain ⟨g, hg, pg, eg⟩ := scaleGauss_density (V := V) (broadScale_pos h0 h1)
  have h2 : 0 < 1 - ε := by linarith
  refine ⟨fun x => (1 - ε) * f x + ε * g x, (contDiff_const.mul hf).add (contDiff_const.mul hg),
    fun x => add_pos (mul_pos h2 (pf x)) (mul_pos h0 (pg x)), ?_⟩
  unfold twoScale mix
  rw [ef, eg, ← withDensity_smul _ hf.continuous.measurable.ennreal_ofReal,
    ← withDensity_smul _ hg.continuous.measurable.ennreal_ofReal,
    ← withDensity_add_left (hf.continuous.measurable.ennreal_ofReal.const_smul _)]
  congr 1
  ext x
  rw [ENNReal.ofReal_add (mul_pos h2 (pf x)).le (mul_pos h0 (pg x)).le, ENNReal.ofReal_mul h2.le,
    ENNReal.ofReal_mul h0.le]
  rfl

/-! ### The deficit of the mixture -/

namespace Datum
variable {ι : Type*} [Fintype ι]
  {H : ι → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
  [∀ j, FiniteDimensional ℝ (H j)] [∀ j, MeasurableSpace (H j)] [∀ j, BorelSpace (H j)]
  {D : Datum ι V H}

/-- The deficit bound `δ(X_ε) ≤ (C - 1) H₂(ε)` in geometric coordinates. -/
theorem IsGeom.deficit_twoScale_le (hG : D.IsGeom) (hC : 1 ≤ ∑ j, D.c j) {ε : ℝ} (h0 : 0 < ε)
    (h1 : ε < 1 / 2) : D.deficit (twoScale V ε) ≤ ((∑ j, D.c j) - 1) * binEntropy ε := by
  have hε : ε < 1 := by linarith
  rw [hG.deficit_eq (isAdm_twoScale h0 h1)]
  simp_rw [fun j => twoScale_map h0 h1 (D.B j) (hG.coisom j)]
  have e1 := gkl_twoScale (V := V) h0 h1
  have e2 := fun j => gkl_twoScale (V := H j) h0 h1
  simp only [gkl] at e1 e2
  unfold gkl
  rw [e1]
  simp_rw [e2]
  set L := -((1 - ε) * log ε + ε * log (broadScale ε))
  set I : ι → ℝ := fun j => labelInfo ε (scaleGauss (H j) ε) (scaleGauss (H j) (broadScale ε))
  set I₀ := labelInfo ε (scaleGauss V ε) (scaleGauss V (broadScale ε))
  have hI : ∀ j, I j ≤ I₀ := fun j => by
    have := labelInfo_map_le (scaleGauss V ε) (scaleGauss V (broadScale ε)) (D.B j).measurable h0 hε
    rwa [scaleGauss_map_coisometry _ (hG.coisom j), scaleGauss_map_coisometry _ (hG.coisom j)]
      at this
  have hs : ∑ j, D.c j * ((finrank ℝ (H j) : ℝ) * L - I j) =
      (finrank ℝ V : ℝ) * L - ∑ j, D.c j * I j := by
    rw [← sum_finrank hG.coisom hG.resolve, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have := scale_label_deficit_le D.c I (total := I₀) (fun j => (D.cpos j).le) hI hC
    (labelInfo_le_binEntropy _ _ h0 hε)
  change (finrank ℝ V : ℝ) * L - I₀ - ∑ j, D.c j * ((finrank ℝ (H j) : ℝ) * L - I j) ≤ _
  rw [hs]
  linarith

/-- The deficit of the mixture vanishes as `ε ↓ 0`. -/
theorem IsGeom.tendsto_deficit_twoScale (hG : D.IsGeom) (hC : 1 ≤ ∑ j, D.c j) :
    Filter.Tendsto (fun ε => D.deficit (twoScale V ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h2 := binEntropy_tendsto_right_zero.const_mul ((∑ j, D.c j) - 1)
  rw [mul_zero] at h2
  have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), ε ∈ Set.Ioo (0 : ℝ) (1 / 2) :=
    Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 ?_ ?_
  · filter_upwards [hev] with ε hε
    exact deficit_nonneg (isAdm_twoScale hε.1 hε.2) hG.BL_ne_top
  · filter_upwards [hev] with ε hε
    exact hG.deficit_twoScale_le hC hε.1 hε.2

end Datum
end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
