import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GaussianConcentration
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- Complex Gaussian law with total variance `v`. -/
noncomputable def circularGaussian (v : ℝ≥0) : Measure ℂ :=
  (((gaussianReal 0 (v/2)).prod (gaussianReal 0 (v/2))) : Measure (ℝ × ℝ)).map
    Complex.measurableEquivRealProd.symm

instance circularGaussian_isProbabilityMeasure (v : ℝ≥0) :
    IsProbabilityMeasure (circularGaussian v) := by
  unfold circularGaussian
  exact (Measure.isProbabilityMeasure_map_iff
    Complex.measurableEquivRealProd.symm.measurable.aemeasurable).2 inferInstance

/-- The Cartesian density of the circular Gaussian reference. -/
theorem circular_gaussian_density (v : ℝ≥0) (hv : 0 < v) :
    circularGaussian v = volume.withDensity (fun z =>
      ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹ * Real.exp (-(‖z‖^2) / (v : ℝ)))) := by
  let e := Complex.measurableEquivRealProd.symm
  let g (p : ℝ × ℝ) := gaussianPDF 0 (v/2) p.1 * gaussianPDF 0 (v/2) p.2
  have hg := measurable_gaussianPDF 0 (v/2)
  have hpos : v/2 ≠ 0 := (div_pos hv (by norm_num)).ne'
  have hMP : MeasurePreserving e volume volume := Complex.volume_preserving_equiv_real_prod.symm
  ext S hS
  rw [circularGaussian, gaussianReal_of_var_ne_zero _ hpos, prod_withDensity hg hg,
    Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS),
    withDensity_apply _ hS]
  change ∫⁻ p in e ⁻¹' S, g p = _
  have h := hMP.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun z => g (e.symm z)) S
  simp only [e.symm_apply_apply] at h
  rw [h]
  refine setLIntegral_congr_fun hS fun z _ => ?_
  change gaussianPDF 0 (v/2) z.re * gaussianPDF 0 (v/2) z.im = _
  simp only [gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [gaussianPDFReal, sub_zero, NNReal.coe_div, NNReal.coe_ofNat]
  have hvR : 0 < (v : ℝ) := hv
  have hScale : (2 : ℝ)*Real.pi*((v : ℝ)/2) = Real.pi*(v : ℝ) := by ring
  have hDenom : (2 : ℝ)*((v : ℝ)/2) = (v : ℝ) := by ring
  rw [hScale, hDenom]
  calc
    _ = (Real.sqrt (Real.pi * (v : ℝ)))⁻¹ ^ 2 *
        (Real.exp (-(z.re^2) / (v : ℝ)) * Real.exp (-(z.im^2) / (v : ℝ))) := by ring
    _ = _ := by
      rw [inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_add,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 2
      ring

/-- The value of the circular Gaussian reference on a positive-radius polar set. -/
theorem circular_gaussian_polar_lintegral (v : ℝ≥0) (hv : 0 < v)
    (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z ∂circularGaussian v =
      ∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹ * p.1 *
          Real.exp (-(p.1^2) / (v : ℝ))) * f (Complex.polarCoord.symm p) := by
  rw [circular_gaussian_density v hv, lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) hf.aemeasurable]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp => ?_
  have hp₀ : 0 ≤ p.1 := hp.1.le
  change ENNReal.ofReal p.1 * (ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹ *
    Real.exp (-(‖Complex.polarCoord.symm p‖^2) / (v : ℝ))) * f (Complex.polarCoord.symm p)) = _
  rw [Complex.norm_polarCoord_symm, sq_abs, ← mul_assoc, ← ENNReal.ofReal_mul hp₀]
  congr 2
  ring

local instance : Fact (0 < (2 * Real.pi)) := ⟨by positivity⟩

/-- Rayleigh law with the circular Gaussian variance parameter `v`. -/
noncomputable def circularGaussianRadius (v : ℝ≥0) : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun r =>
    ENNReal.ofReal (2*r/(v : ℝ) * Real.exp (-(r^2)/(v : ℝ)))

/-- Reconstruct a complex coordinate from radius and a full turn of phase. -/
noncomputable def circularGaussianUnpolar (p : ℝ × AddCircle (2 * Real.pi)) : ℂ :=
  (p.1 : ℂ) * AddCircle.toCircle p.2

private theorem measurable_circularGaussianUnpolar : Measurable circularGaussianUnpolar := by
  have hc : Continuous (fun t : AddCircle (2 * Real.pi) => (AddCircle.toCircle t : ℂ)) :=
    continuous_subtype_val.comp AddCircle.continuous_toCircle
  exact (Complex.continuous_ofReal.measurable.comp measurable_fst).mul (hc.measurable.comp measurable_snd)

private theorem circularGaussianUnpolar_mk (r t : ℝ) :
    circularGaussianUnpolar (r, t) = Complex.polarCoord.symm (r,t) := by
  have hp : 0 < 2 * Real.pi := by positivity
  rw [circularGaussianUnpolar, AddCircle.toCircle_apply_mk, div_self hp.ne', one_mul,
    Circle.coe_exp, Complex.exp_mul_I, Complex.polarCoord_symm_apply]
  simp [Complex.ofReal_cos, Complex.ofReal_sin]

private theorem complex_angle_interval_map :
    let θ : Measure ℝ := (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
      (fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹)
    θ.map ((↑) : ℝ → AddCircle (2 * Real.pi)) = AddCircle.haarAddCircle := by
  intro θ
  let g := ((↑) : ℝ → AddCircle (2 * Real.pi))
  have hp : 0 < 2 * Real.pi := by positivity
  have hMap : (volume.restrict (Ioc (-Real.pi) Real.pi)).map g = volume := by
    have h := (AddCircle.measurePreserving_mk (T := 2 * Real.pi) (-Real.pi)).map_eq
    rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
  have hg : Measurable g := (AddCircle.continuous_mk' _).measurable
  rw [show θ = (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
    (fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹) by rfl,
    withDensity_const, restrict_Ioo_eq_restrict_Ioc, Measure.map_smul _ hg.aemeasurable,
    hMap, AddCircle.volume_eq_smul_haarAddCircle, smul_smul, ENNReal.ofReal_inv_of_pos hp,
    ENNReal.inv_mul_cancel (by positivity) ENNReal.ofReal_ne_top, one_smul]

/-- The measured circular Gaussian reference is exactly the synthesis of
independent Rayleigh radii and normalized Haar phases. -/
theorem circular_gaussian_polar_product (v : ℝ≥0) (hv : 0 < v) :
    ((circularGaussianRadius v).prod AddCircle.haarAddCircle).map circularGaussianUnpolar =
      circularGaussian v := by
  let θ : Measure ℝ := (volume.restrict (Ioo (-Real.pi) Real.pi)).withDensity
    (fun _ => ENNReal.ofReal (2 * Real.pi)⁻¹)
  let g := ((↑) : ℝ → AddCircle (2 * Real.pi))
  have hg : Measurable g := (AddCircle.continuous_mk' _).measurable
  have hθ : θ.map g = AddCircle.haarAddCircle := complex_angle_interval_map
  have : SFinite θ := by
    dsimp [θ]
    rw [withDensity_const]
    infer_instance
  rw [← hθ, ← Measure.map_id (μ := circularGaussianRadius v),
    Measure.map_prod_map (circularGaussianRadius v) θ measurable_id hg,
    Measure.map_map measurable_circularGaussianUnpolar (measurable_id.prodMap hg)]
  have hComp : circularGaussianUnpolar ∘ Prod.map id g = (⇑Complex.polarCoord.symm) := by
    funext p
    exact circularGaussianUnpolar_mk p.1 p.2
  rw [hComp]
  let density (r : ℝ) := ENNReal.ofReal (2*r/(v : ℝ) * Real.exp (-(r^2)/(v : ℝ)))
  have hd : Measurable density := by unfold density; fun_prop
  have hProd : (circularGaussianRadius v).prod θ =
      (volume.restrict Complex.polarCoord.target).withDensity
        (fun p => density p.1 * ENNReal.ofReal (2 * Real.pi)⁻¹) := by
    rw [circularGaussianRadius, show θ = _ by rfl, prod_withDensity hd measurable_const,
      Complex.polarCoord_target, Measure.prod_restrict]
    rfl
  rw [hProd]
  have hPolar : Measurable (⇑Complex.polarCoord.symm) := by
    simp only [show (⇑Complex.polarCoord.symm) = (fun p : ℝ × ℝ =>
      (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)) by
        funext p; exact Complex.polarCoord_symm_apply p]
    fun_prop
  ext s hs
  simp_rw [← lintegral_indicator_one hs]
  have hTest : Measurable (s.indicator (1 : ℂ → ℝ≥0∞)) := measurable_const.indicator hs
  have hApplied : Measurable (fun p : ℝ × ℝ => s.indicator 1 (Complex.polarCoord.symm p)) :=
    hTest.comp hPolar
  have hWeight : Measurable (fun p : ℝ × ℝ => density p.1 * ENNReal.ofReal (2 * Real.pi)⁻¹) :=
    (hd.comp measurable_fst).mul measurable_const
  rw [lintegral_map hTest hPolar,
    lintegral_withDensity_eq_lintegral_mul₀ hWeight.aemeasurable hApplied.aemeasurable,
    circular_gaussian_polar_lintegral v hv _ hTest]
  refine setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet fun p hp => ?_
  have hp₀ : 0 ≤ p.1 := hp.1.le
  change (ENNReal.ofReal (2*p.1/(v : ℝ) * Real.exp (-(p.1^2)/(v : ℝ))) *
    ENNReal.ofReal (2*Real.pi)⁻¹) * s.indicator 1 (Complex.polarCoord.symm p) = _
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 2
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hvR : (v : ℝ) ≠ 0 := by exact_mod_cast hv.ne'
  field_simp

/-- Rayleigh normalization follows from the probability of the normalized
Haar phase and the polar synthesis law. -/
theorem circular_gaussian_radius_isProbabilityMeasure (v : ℝ≥0) (hv : 0 < v) :
    IsProbabilityMeasure (circularGaussianRadius v) := by
  constructor
  have h := congrArg (fun μ : Measure ℂ => μ univ) (circular_gaussian_polar_product v hv)
  rw [Measure.map_apply measurable_circularGaussianUnpolar MeasurableSet.univ,
    Set.preimage_univ, ← Set.univ_prod_univ, Measure.prod_prod] at h
  simpa only [measure_univ (μ := AddCircle.haarAddCircle), mul_one,
    measure_univ (μ := circularGaussian v)] using h


/-- The finite independent circular Gaussian product law. -/
noncomputable def circularGaussianVec (d : ℕ) (v : ℝ≥0) : Measure (Fin d → ℂ) :=
  Measure.pi fun _ => circularGaussian v

/-- The separate vector of independent Gaussian radii and Haar phases
synthesizes the correct vector Gaussian reference distribution. -/
theorem circular_gaussian_polar_product_vec (d : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    let ρ : Measure (Fin d → ℝ) := Measure.pi fun _ => circularGaussianRadius v
    let ϕ : Measure (Fin d → AddCircle (2 * Real.pi)) := Measure.pi fun _ => AddCircle.haarAddCircle
    (ρ.prod ϕ).map (fun p i => circularGaussianUnpolar (p.1 i, p.2 i)) = circularGaussianVec d v := by
  intro ρ ϕ
  let _ := circular_gaussian_radius_isProbabilityMeasure v hv
  let τ : Measure (Fin d → (ℝ × AddCircle (2 * Real.pi))) :=
    Measure.pi fun _ => (circularGaussianRadius v).prod AddCircle.haarAddCircle
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ (AddCircle (2 * Real.pi)) (Fin d)
  have he : MeasurePreserving e τ (ρ.prod ϕ) :=
    measurePreserving_arrowProdEquivProdArrow _ _ _ (fun _ => circularGaussianRadius v) (fun _ => AddCircle.haarAddCircle)
  have heq : (fun p i => circularGaussianUnpolar (p.1 i,p.2 i)) ∘ e =
      (fun p i => circularGaussianUnpolar (p i)) := rfl
  have hSynth : Measurable (fun p : (Fin d → ℝ) × (Fin d → AddCircle (2 * Real.pi)) =>
      fun i => circularGaussianUnpolar (p.1 i, p.2 i)) := by
    refine Measurable.of_eval fun i => ?_
    exact measurable_circularGaussianUnpolar.comp
      (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  rw [← he.map_eq, Measure.map_map hSynth e.measurable, heq]
  unfold τ circularGaussianVec
  rw [Measure.pi_map_pi fun _ => measurable_circularGaussianUnpolar.aemeasurable]
  simp_rw [circular_gaussian_polar_product v hv]

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"

end InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse
