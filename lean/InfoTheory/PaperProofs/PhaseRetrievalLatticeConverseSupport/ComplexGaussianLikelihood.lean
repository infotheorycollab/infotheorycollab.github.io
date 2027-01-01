import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexGaussianPolarReference
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexConverse
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.ComplexJacobian

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal NNReal

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private theorem complex_gaussian_pi_lintegral : ∀ (d : ℕ)
    (f : Fin d → ℂ → ℝ≥0∞), (∀ i, Measurable (f i)) →
    (∫⁻ z, ∏ i, f i (z i) ∂(volume : Measure (Fin d → ℂ))) =
      ∏ i, ∫⁻ z, f i z := by
  intro d
  induction d with
  | zero =>
    intro f hf
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_one, volume_pi, Measure.pi_univ]
  | succ d ih =>
    intro f hf
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d+1) => ℂ) 0
    have he : MeasurePreserving e volume ((volume : Measure ℂ).prod (volume : Measure (Fin d → ℂ))) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d+1) => (volume : Measure ℂ)) 0
    rw [← he.symm.lintegral_comp_emb e.symm.measurableEmbedding]
    have hComp : (fun x : Fin (d+1) → ℂ => ∏ i, f i (x i)) ∘ e.symm =
        (fun p : ℂ × (Fin d → ℂ) => f 0 p.1 * ∏ j : Fin d, f j.succ (p.2 j)) := by
      ext ⟨a,b⟩
      rw [Function.comp_apply, Fin.prod_univ_succ] <;> rfl
    change (∫⁻ p, ((fun x : Fin (d+1) → ℂ => ∏ i, f i (x i)) ∘ e.symm) p
      ∂((volume : Measure ℂ).prod (volume : Measure (Fin d → ℂ)))) = _
    rw [hComp]
    have hMeas : Measurable (fun b : Fin d → ℂ => ∏ j, f j.succ (b j)) :=
      Finset.measurable_prod _ (fun j _ => (hf j.succ).comp (measurable_pi_apply j))
    have hProd : Measurable (fun p : ℂ × (Fin d → ℂ) => f 0 p.1 * ∏ j, f j.succ (p.2 j)) :=
      ((hf 0).comp measurable_fst).mul (hMeas.comp measurable_snd)
    rw [lintegral_prod _ hProd.aemeasurable]
    simp_rw [lintegral_const_mul _ hMeas]
    rw [lintegral_mul_const _ (hf 0), ih (fun j => f j.succ) (fun j => hf j.succ), Fin.prod_univ_succ]

/-- Density of the independent circular Gaussian vector at scale `v`. -/
theorem circular_gaussian_vector_density (d : ℕ) (v : ℝ≥0) (hv : 0 < v) :
    (Measure.pi fun _ : Fin d => circularGaussian v) =
      volume.withDensity (fun z => ENNReal.ofReal
        ((Real.pi * (v : ℝ))⁻¹ ^ d * Real.exp (-(complexEnergy z)/(v : ℝ)))) := by
  let f (z : ℂ) := ENNReal.ofReal ((Real.pi * (v : ℝ))⁻¹ * Real.exp (-(‖z‖^2)/(v : ℝ)))
  have hf : Measurable f := by unfold f; fun_prop
  have hπ : (Measure.pi fun _ : Fin d => circularGaussian v) =
      volume.withDensity (fun z : Fin d → ℂ => ∏ i, f (z i)) := by
    refine Measure.pi_eq fun s hs => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hIndicator (z : Fin d → ℂ) : (Set.univ.pi s).indicator (fun z => ∏ i, f (z i)) z =
        ∏ i, (s i).indicator f (z i) := by
      by_cases hz : z ∈ Set.univ.pi s
      · rw [indicator_of_mem hz]
        exact Finset.prod_congr rfl fun i _ => (indicator_of_mem (hz i (mem_univ i)) f).symm
      · rw [indicator_of_notMem hz]
        simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at hz
        obtain ⟨i, hi⟩ := hz
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi f)).symm
    simp_rw [hIndicator]
    rw [complex_gaussian_pi_lintegral _ _ (fun i => hf.indicator (hs i))]
    exact Finset.prod_congr rfl fun i _ => by
      rw [lintegral_indicator (hs i), circular_gaussian_density v hv, withDensity_apply _ (hs i)]
  rw [hπ]
  congr 1
  funext z
  unfold f
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => by positivity), Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum]
  congr 3
  rw [← Finset.sum_div, Finset.sum_neg_distrib, complexEnergy]

/-- The standard signal Gaussian agrees with unit circular variance. -/
theorem std_complex_gaussian_is_circular : stdComplexGaussian = circularGaussian 1 := by
  unfold stdComplexGaussian circularGaussian
  simp only [one_div]
  rfl

/-- The Gaussian signal's density after an invertible complex sensing map. -/
theorem std_complex_gaussian_linear_density {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ)
    (hA : A.det ≠ 0) :
    (stdComplexGaussianVec d).map (fun x => A *ᵥ x) =
      volume.withDensity (fun y => ENNReal.ofReal
        ((Real.pi⁻¹)^d * (‖A.det‖^2)⁻¹ * Real.exp (-(complexEnergy (A⁻¹ *ᵥ y))))) := by
  have hdet : (Matrix.toLin' A).det ≠ 0 := by rwa [LinearMap.det_toLin']
  let e := ((Matrix.toLin' A).equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (x : Fin d → ℂ) : e x = A *ᵥ x := rfl
  have heinv (y : Fin d → ℂ) : e.symm y = A⁻¹ *ᵥ y := by
    apply e.injective
    rw [e.apply_symm_apply, he, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),
      Matrix.one_mulVec]
  let g (x : Fin d → ℂ) := ENNReal.ofReal ((Real.pi⁻¹)^d * Real.exp (-(complexEnergy x)))
  have hg : Measurable g := by unfold g complexEnergy; fun_prop
  have hJ : (volume : Measure (Fin d → ℂ)).map e = ENNReal.ofReal ((‖A.det‖^2)⁻¹) • volume := by
    change (volume : Measure (Fin d → ℂ)).map (Matrix.toLin' A) = _
    rw [complex_linear_map_addHaar volume _ hdet, LinearMap.det_toLin']
  have hMP : MeasurePreserving e volume (volume.map e) := ⟨e.measurable, rfl⟩
  have hStd : stdComplexGaussianVec d = volume.withDensity g := by
    unfold stdComplexGaussianVec
    simp_rw [std_complex_gaussian_is_circular]
    rw [circular_gaussian_vector_density d 1 (by norm_num)]
    simp only [NNReal.coe_one, mul_one, div_one, g]
  change (stdComplexGaussianVec d).map e = _
  ext s hs
  rw [hStd, Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  have h := hMP.setLIntegral_comp_preimage_emb e.measurableEmbedding (fun y => g (e.symm y)) s
  simp only [e.symm_apply_apply] at h
  have hg' : Measurable (fun y => g (e.symm y)) := hg.comp e.symm.measurable
  rw [h, hJ, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hg']
  refine setLIntegral_congr_fun hs fun y _ => ?_
  rw [heinv]
  dsimp only [g]
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- Exact likelihood ratio of the complex sensing vector relative to the
independent reference of circular variance `d`, before changing to polar
coordinates. -/
theorem complex_sensing_cartesian_likelihood {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℂ) (hA : A.det ≠ 0) :
    let μ := Measure.pi fun _ : Fin d => circularGaussian (d : ℝ≥0)
    (stdComplexGaussianVec d).map (fun x => A *ᵥ x) = μ.withDensity (fun y => ENNReal.ofReal
      ((d : ℝ)^d * (‖A.det‖^2)⁻¹ * Real.exp
        (-(complexEnergy (A⁻¹ *ᵥ y)) + complexEnergy y / (d : ℝ)))) := by
  intro μ
  let f (y : Fin d → ℂ) := ENNReal.ofReal ((Real.pi * (d : ℝ))⁻¹ ^ d *
    Real.exp (-(complexEnergy y)/(d : ℝ)))
  let L (y : Fin d → ℂ) := ENNReal.ofReal ((d : ℝ)^d * (‖A.det‖^2)⁻¹ * Real.exp
    (-(complexEnergy (A⁻¹ *ᵥ y)) + complexEnergy y / (d : ℝ)))
  have hmF : Measurable f := by unfold f complexEnergy; fun_prop
  have hmL : Measurable L := by
    have hmul : Measurable (fun y => A⁻¹ *ᵥ y) := by
      change Measurable (fun y : Fin d → ℂ => fun i => ∑ j, A⁻¹ i j * y j)
      fun_prop
    have hE : Measurable (@complexEnergy d) := by unfold complexEnergy; fun_prop
    exact (measurable_const.mul (Real.measurable_exp.comp
      ((hE.comp hmul).neg.add (hE.div_const _)))).ennreal_ofReal
  have hμ : μ = volume.withDensity f := by
    simpa only [NNReal.coe_natCast, f, μ] using
      (circular_gaussian_vector_density d (d : ℝ≥0) (by exact_mod_cast hd))
  change _ = μ.withDensity L
  rw [std_complex_gaussian_linear_density A hA, hμ, ← withDensity_mul volume hmF hmL]
  congr 1
  funext y
  simp only [Pi.mul_apply, f, L, ← ENNReal.ofReal_mul (by positivity : 0 ≤
    (Real.pi * (d : ℝ))⁻¹ ^ d * Real.exp (-(complexEnergy y)/(d : ℝ)))]
  congr 1
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hexp : -(complexEnergy y)/(d : ℝ) +
      (-(complexEnergy (A⁻¹ *ᵥ y)) + complexEnergy y/(d : ℝ)) =
      -(complexEnergy (A⁻¹ *ᵥ y)) := by ring
  have hpow : (Real.pi * (d : ℝ))⁻¹ ^ d * (d : ℝ)^d = (Real.pi⁻¹)^d := by
    rw [← mul_pow]
    congr 1
    field_simp
  symm
  calc
    _ = ((Real.pi * (d : ℝ))⁻¹ ^ d * (d : ℝ)^d) * (‖A.det‖^2)⁻¹ *
        (Real.exp (-(complexEnergy y)/(d : ℝ)) *
          Real.exp (-(complexEnergy (A⁻¹ *ᵥ y)) + complexEnergy y/(d : ℝ))) := by ring
    _ = _ := by rw [hpow, ← Real.exp_add, hexp]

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
