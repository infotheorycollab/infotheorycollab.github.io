import InfoTheory.PaperProofs.BrascampLiebStabilityExponentsSupport.KLTools
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! # Admissible laws and differential entropy

Laws are probability measures on a finite-dimensional real inner product space. A law is
admissible when it has a Lebesgue density, a finite second moment and a finite differential
entropy. The main tool is the exact relation between differential entropy and relative entropy
to the standard Gaussian. Lemma 1 of the paper is `IsAdm.map_surjective`. -/

noncomputable section
namespace InfoTheory.PaperProofs.BrascampLiebStabilityExponents
open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace W] [BorelSpace W]

/-- Differential entropy in nats, `h(μ) = -∫ log (dμ/dx) dμ`. -/
def dEnt (μ : Measure V) : ℝ := -∫ x, llr μ volume x ∂μ

/-- The admissible domain: a Lebesgue density, a finite second moment, a finite entropy. -/
structure IsAdm (μ : Measure V) : Prop where
  prob : IsProbabilityMeasure μ
  ac : μ ≪ volume
  sq : Integrable (fun x => ‖x‖ ^ 2) μ
  ent : Integrable (llr μ volume) μ

variable (V) in
/-- Normalization of the standard Gaussian density. -/
def gaussNorm : ℝ := (2 * π) ^ (finrank ℝ V / 2 : ℝ)

variable (V) in
theorem gaussNorm_pos : 0 < gaussNorm V := by unfold gaussNorm; positivity

/-- The standard Gaussian density. -/
def gaussPdf (x : V) : ℝ := (gaussNorm V)⁻¹ * exp (-(1 / 2) * ‖x‖ ^ 2)

theorem gaussPdf_pos (x : V) : 0 < gaussPdf x :=
  mul_pos (inv_pos.mpr (gaussNorm_pos V)) (exp_pos _)

theorem measurable_gaussPdf : Measurable (gaussPdf (V := V)) := by unfold gaussPdf; fun_prop

theorem integral_gauss_exp : ∫ x : V, exp (-(1 / 2) * ‖x‖ ^ 2) = gaussNorm V := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by norm_num)]
  unfold gaussNorm
  congr 1
  ring

theorem stdGaussian_eq_withDensity :
    stdGaussian V = volume.withDensity (fun x => ENNReal.ofReal (gaussPdf x)) := by
  have hi : Integrable (fun x : V => exp (-(1 / 2) * ‖x‖ ^ 2)) :=
    .of_integral_ne_zero (by rw [integral_gauss_exp]; exact (gaussNorm_pos V).ne')
  have hprob : IsProbabilityMeasure
      (volume.withDensity (fun x : V => ENNReal.ofReal (gaussPdf x))) := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    simp only [gaussPdf]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
        (ae_of_all _ fun x => (gaussPdf_pos x).le), integral_const_mul, integral_gauss_exp, inv_mul_cancel₀ (gaussNorm_pos V).ne',
      ENNReal.ofReal_one]
  refine (Measure.ext_of_charFun ?_).symm
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by exact measurable_gaussPdf.ennreal_ofReal)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have h := GaussianFourier.integral_cexp_neg_mul_sq_norm_add (V := V)
    (b := (1 / 2 : ℂ)) (by norm_num) Complex.I t
  have hc : ((π : ℂ) / (1 / 2)) ^ (finrank ℝ V / 2 : ℂ) = (gaussNorm V : ℂ) := by
    unfold gaussNorm
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast
    congr 1
    ring
  rw [hc] at h
  calc ∫ x : V, (ENNReal.ofReal (gaussPdf x)).toReal • Complex.exp (⟪x, t⟫ * Complex.I)
      = ∫ x : V, (gaussNorm V : ℂ)⁻¹ *
          Complex.exp (-(1 / 2) * ‖x‖ ^ 2 + Complex.I * ⟪t, x⟫) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only
        rw [ENNReal.toReal_ofReal (gaussPdf_pos x).le, gaussPdf, Complex.real_smul]
        push_cast
        rw [mul_assoc, ← Complex.exp_add, real_inner_comm, mul_comm Complex.I]
    _ = _ := by
        rw [integral_const_mul, h, ← mul_assoc,
          inv_mul_cancel₀ (by exact_mod_cast (gaussNorm_pos V).ne'), one_mul, Complex.I_sq]
        congr 1
        ring

theorem stdGaussian_ac : stdGaussian V ≪ volume := by
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

theorem volume_ac_stdGaussian : (volume : Measure V) ≪ stdGaussian V := by
  rw [stdGaussian_eq_withDensity]
  refine withDensity_absolutelyContinuous' measurable_gaussPdf.ennreal_ofReal.aemeasurable
    (ae_of_all _ fun x => ?_)
  exact (ENNReal.ofReal_pos.mpr (gaussPdf_pos x)).ne'

theorem llr_stdGaussian : llr (stdGaussian V) volume =ᵐ[volume]
    fun x => -log (gaussNorm V) - ‖x‖ ^ 2 / 2 := by
  have h := Measure.rnDeriv_withDensity (volume : Measure V)
    (f := fun x => ENNReal.ofReal (gaussPdf x)) measurable_gaussPdf.ennreal_ofReal
  rw [← stdGaussian_eq_withDensity] at h
  filter_upwards [h] with x hx
  rw [llr_def]
  simp only
  rw [hx, ENNReal.toReal_ofReal (gaussPdf_pos x).le, gaussPdf,
    log_mul (inv_pos.mpr (gaussNorm_pos V)).ne' (exp_pos _).ne', log_inv, log_exp]
  ring

theorem llr_split_gaussian {μ : Measure V} [IsProbabilityMeasure μ] (hac : μ ≪ volume) :
    llr μ volume =ᵐ[μ] fun x => llr μ (stdGaussian V) x + (-log (gaussNorm V) - ‖x‖ ^ 2 / 2) := by
  have h1 : μ ≪ stdGaussian V := hac.trans volume_ac_stdGaussian
  filter_upwards [hac.ae_le (Measure.rnDeriv_mul_rnDeriv (κ := volume) h1),
    Measure.rnDeriv_pos h1, h1.ae_le (Measure.rnDeriv_lt_top μ (stdGaussian V)),
    h1.ae_le (Measure.rnDeriv_pos stdGaussian_ac),
    hac.ae_le (Measure.rnDeriv_lt_top (stdGaussian V) volume), hac.ae_le llr_stdGaussian]
    with x hx p1 t1 p2 t2 hg
  rw [← hg]
  simp only [llr_def]
  rw [← hx, Pi.mul_apply, ENNReal.toReal_mul,
    log_mul (ENNReal.toReal_pos p1.ne' t1.ne).ne' (ENNReal.toReal_pos p2.ne' t2.ne).ne']

theorem IsAdm.kl_ne_top {μ : Measure V} (h : IsAdm μ) : klDiv μ (stdGaussian V) ≠ ∞ := by
  have := h.prob
  refine klDiv_ne_top (h.ac.trans volume_ac_stdGaussian) ?_
  have hi : Integrable (fun x : V => -log (gaussNorm V) - ‖x‖ ^ 2 / 2) μ :=
    (integrable_const _).sub (h.sq.div_const 2)
  refine (h.ent.sub hi).congr ?_
  filter_upwards [llr_split_gaussian h.ac] with x hx
  rw [Pi.sub_apply, hx]
  ring

theorem isAdm_of_kl {μ : Measure V} [IsProbabilityMeasure μ]
    (hsq : Integrable (fun x => ‖x‖ ^ 2) μ) (hkl : klDiv μ (stdGaussian V) ≠ ∞) : IsAdm μ := by
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp hkl
  have hac' := hac.trans stdGaussian_ac
  refine ⟨inferInstance, hac', hsq, ?_⟩
  exact (hint.add ((integrable_const _).sub (hsq.div_const 2))).congr (llr_split_gaussian hac').symm

/-- `h(X) = (n/2) log (2π) + E‖X‖²/2 - D(X ‖ G)`. -/
theorem IsAdm.dEnt_eq {μ : Measure V} (h : IsAdm μ) :
    dEnt μ = log (gaussNorm V) + (∫ x, ‖x‖ ^ 2 ∂μ) / 2 - (klDiv μ (stdGaussian V)).toReal := by
  have := h.prob
  obtain ⟨hac, hint⟩ := klDiv_ne_top_iff.mp h.kl_ne_top
  have hi : Integrable (fun x : V => -log (gaussNorm V) - ‖x‖ ^ 2 / 2) μ :=
    (integrable_const _).sub (h.sq.div_const 2)
  have h2 : ∫ x, (-log (gaussNorm V) - ‖x‖ ^ 2 / 2) ∂μ =
      -log (gaussNorm V) - (∫ x, ‖x‖ ^ 2 ∂μ) / 2 := by
    rw [integral_sub (integrable_const _) (h.sq.div_const 2), integral_div]
    simp
  rw [toReal_klDiv_of_measure_eq hac (by simp), dEnt, integral_congr_ae (llr_split_gaussian h.ac),
    integral_add hint hi, h2]
  ring

/-! ### Images of laws under linear maps -/

/-- Mean square is integrable for the image under a continuous linear map. -/
theorem integrable_sq_map {μ : Measure V} (hsq : Integrable (fun x => ‖x‖ ^ 2) μ)
    (L : V →L[ℝ] W) : Integrable (fun y => ‖y‖ ^ 2) (μ.map L) := by
  rw [integrable_map_measure (by fun_prop) L.measurable.aemeasurable]
  refine (hsq.const_mul (‖L‖ ^ 2)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
  simp only [Function.comp_apply, norm_pow, norm_norm]
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) 2

theorem integral_sq_map (μ : Measure V) (L : V →L[ℝ] W) :
    ∫ y, ‖y‖ ^ 2 ∂(μ.map L) = ∫ x, ‖L x‖ ^ 2 ∂μ :=
  integral_map L.measurable.aemeasurable (by fun_prop)

/-- The adjoint of a coisometry is an isometry, so standard Gaussians map to standard
Gaussians. -/
theorem stdGaussian_map_coisometry (P : V →L[ℝ] W)
    (hP : P ∘L (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ W) :
    (stdGaussian V).map P = stdGaussian W := by
  have := isProb_map (stdGaussian V) P.measurable
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_apply, integral_map P.measurable.aemeasurable (by fun_prop), charFun_stdGaussian]
  have h : ∀ x : V, ⟪P x, t⟫ = ⟪x, ContinuousLinearMap.adjoint P t⟫ := fun x =>
    (ContinuousLinearMap.adjoint_inner_right P x t).symm
  simp_rw [h]
  rw [← charFun_apply, charFun_stdGaussian]
  have hn : ‖ContinuousLinearMap.adjoint P t‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right, ← real_inner_self_eq_norm_sq]
    have := DFunLike.congr_fun hP t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this
    rw [this]
  have hn' : (‖ContinuousLinearMap.adjoint P t‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by exact_mod_cast hn
  rw [hn']

theorem IsAdm.map_coisometry {μ : Measure V} (h : IsAdm μ) (P : V →L[ℝ] W)
    (hP : P ∘L (ContinuousLinearMap.adjoint P) = ContinuousLinearMap.id ℝ W) :
    IsAdm (μ.map P) := by
  have := h.prob
  have := isProb_map μ P.measurable
  refine isAdm_of_kl (integrable_sq_map h.sq P) ?_
  rw [← stdGaussian_map_coisometry P hP]
  exact ne_top_of_le_ne_top h.kl_ne_top (klDiv_map_le _ _ P.measurable)

/-- The factor by which an invertible linear map scales Lebesgue measure. -/
theorem exists_volume_map (A : V ≃L[ℝ] W) :
    ∃ s : ℝ, 0 < s ∧ (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W) := by
  have : Measure.IsAddHaarMeasure ((volume : Measure V).map A) := A.isAddHaarMeasure_map volume
  refine ⟨(Measure.addHaarScalarFactor ((volume : Measure V).map A) volume : ℝ), ?_, ?_⟩
  · exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  · rw [ENNReal.ofReal_coe_nnreal]
    exact Measure.isAddLeftInvariant_eq_smul _ _

/-- Change of variables for the log-density. -/
theorem llr_map_equiv {μ : Measure V} [IsProbabilityMeasure μ] (hac : μ ≪ volume) (A : V ≃L[ℝ] W)
    {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W)) :
    (fun x => llr (μ.map A) volume (A x)) =ᵐ[μ] fun x => llr μ volume x + log s := by
  have hm : Measurable A := A.continuous.measurable
  have he : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have := isProb_map μ hm
  have hs0 : ENNReal.ofReal s ≠ 0 := (ENNReal.ofReal_pos.mpr hs).ne'
  have hvac : μ.map A ≪ (volume : Measure W) := by
    have h := hac.map hm
    rw [hA] at h
    exact h.trans Measure.smul_absolutelyContinuous
  have h1 := llr_smul_right (μ := μ.map A) (ν := (volume : Measure W)) hvac (ENNReal.ofReal s)
    hs0 ENNReal.ofReal_ne_top
  rw [← hA] at h1
  have h2 := ae_of_ae_map hm.aemeasurable h1
  filter_upwards [h2, hac.ae_le (he.rnDeriv_map μ volume)] with x hx hr
  rw [ENNReal.toReal_ofReal hs.le] at hx
  have h3 : llr (μ.map A) ((volume : Measure V).map A) (A x) = llr μ volume x := by
    simp only [llr_def]
    rw [hr]
  linarith

/-- Entropy under an invertible linear map: `h(AX) = h(X) - log s`, with `s` the scaling factor
of Lebesgue measure under `A`, that is `s = |det A|⁻¹`. -/
theorem IsAdm.map_equiv {μ : Measure V} (h : IsAdm μ) (A : V ≃L[ℝ] W) {s : ℝ} (hs : 0 < s)
    (hA : (volume : Measure V).map A = ENNReal.ofReal s • (volume : Measure W)) :
    IsAdm (μ.map A) ∧ dEnt (μ.map A) = dEnt μ - log s := by
  have := h.prob
  have hm : Measurable A := A.continuous.measurable
  have he : MeasurableEmbedding A := A.toHomeomorph.measurableEmbedding
  have hl := llr_map_equiv h.ac A hs hA
  constructor
  · refine ⟨isProb_map μ hm, ?_, integrable_sq_map h.sq (A : V →L[ℝ] W), ?_⟩
    · have h' := h.ac.map hm
      rw [hA] at h'
      exact h'.trans Measure.smul_absolutelyContinuous
    · rw [he.integrable_map_iff]
      exact (h.ent.add (integrable_const (log s))).congr hl.symm
  · unfold dEnt
    rw [he.integral_map, integral_congr_ae hl, integral_add h.ent (integrable_const _)]
    simp
    ring

/-- **Lemma 1.** Every surjective linear image of an admissible law is admissible. In
particular its differential entropy is finite. -/
theorem IsAdm.map_surjective {μ : Measure V} (h : IsAdm μ) (L : V →L[ℝ] W)
    (hL : Function.Surjective L) : IsAdm (μ.map L) := by
  have := h.prob
  let K : Submodule ℝ V := (LinearMap.ker (L : V →ₗ[ℝ] W))ᗮ
  have hLK (x : V) : L (K.starProjection x) = L x := by
    have hx : x - K.starProjection x ∈ Kᗮ := K.sub_starProjection_mem_orthogonal x
    rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker] at hx
    have : L (x - K.starProjection x) = 0 := hx
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  let g : K →ₗ[ℝ] W := (L : V →ₗ[ℝ] W) ∘ₗ K.subtype
  have hinj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have h1 : (y : V) ∈ LinearMap.ker (L : V →ₗ[ℝ] W) := hy
    have h2 := (Submodule.mem_orthogonal _ _).mp y.2 _ h1
    exact Subtype.ext (inner_self_eq_zero.mp h2)
  have hsur : Function.Surjective g := fun w => by
    obtain ⟨x, hx⟩ := hL w
    exact ⟨K.orthogonalProjectionOnto x, by rw [← hx, ← hLK x]; rfl⟩
  let A : K ≃L[ℝ] W := (LinearEquiv.ofBijective g ⟨hinj, hsur⟩).toContinuousLinearEquiv
  have hco : K.orthogonalProjectionOnto ∘L (ContinuousLinearMap.adjoint K.orthogonalProjectionOnto) =
      ContinuousLinearMap.id ℝ K := by
    rw [Submodule.adjoint_orthogonalProjectionOnto]
    ext x
    simp
  have hfac : (L : V → W) = A ∘ K.orthogonalProjectionOnto := by
    ext x
    rw [← hLK x]
    rfl
  obtain ⟨s, hs, hA⟩ := exists_volume_map A
  rw [hfac, ← Measure.map_map A.continuous.measurable K.orthogonalProjectionOnto.measurable]
  exact ((h.map_coisometry _ hco).map_equiv A hs hA).1

/-- The standard Gaussian is admissible. -/
theorem isAdm_stdGaussian : IsAdm (stdGaussian V) := by
  refine isAdm_of_kl ?_ (by simp)
  have h : MemLp (id : V → V) 2 (stdGaussian V) := IsGaussian.memLp_two_id
  exact h.integrable_norm_pow (by norm_num)

end InfoTheory.PaperProofs.BrascampLiebStabilityExponents
