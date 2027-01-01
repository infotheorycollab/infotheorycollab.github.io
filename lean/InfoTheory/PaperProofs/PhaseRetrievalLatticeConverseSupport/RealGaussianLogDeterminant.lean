import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.GammaScaling
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianQR
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.DeterminantTails
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Harmonic.Bounds

open MeasureTheory ProbabilityTheory InnerProductSpace Set Filter Asymptotics Function
open scoped ENNReal Topology

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

private noncomputable def gammaLogDeriv (a : ℝ) := deriv Real.Gamma a / Real.Gamma a

private theorem hasDerivAt_log_gamma {a : ℝ} (ha : 0 < a) :
    HasDerivAt (fun a => Real.log (Real.Gamma a)) (gammaLogDeriv a) a := by
  exact ((Real.hasDerivAt_Gamma_of_pos ha).differentiableAt.hasDerivAt).log
    (Real.Gamma_pos_of_pos ha).ne'

private theorem gammaLogDeriv_add_one {a : ℝ} (ha : 0 < a) :
    gammaLogDeriv (a + 1) = gammaLogDeriv a + 1 / a := by
  have hDeriv := (hasDerivAt_id a).mul (Real.hasDerivAt_Gamma_of_pos ha).differentiableAt.hasDerivAt
  have heq : (fun s => s * Real.Gamma s) =ᶠ[𝓝 a] (fun s => Real.Gamma (s + 1)) := by
    filter_upwards [Ioi_mem_nhds ha] with s hs
    exact (Real.Gamma_add_one (ne_of_gt hs)).symm
  have h := (hDeriv.congr_of_eventuallyEq heq.symm).deriv
  have h' := (Real.hasDerivAt_Gamma_of_pos (show 0 < a + 1 by positivity)).differentiableAt.hasDerivAt
  have h'' := (h'.comp a (hasDerivAt_id a |>.add_const 1)).deriv
  change deriv (fun s => Real.Gamma (s + 1)) a = _ at h''
  rw [h] at h''
  simp only [id_eq, mul_one, one_mul] at h''
  rw [gammaLogDeriv, gammaLogDeriv, Real.Gamma_add_one ha.ne', ← h'']
  field_simp [(Real.Gamma_pos_of_pos ha).ne', ha.ne']
  ring

/-- Two adjacent tangent bounds for the logarithmic Gamma derivative, in the form
    needed for the finite-dimensional real sign entropy estimate. -/
theorem gammaLogDeriv_bounds {a : ℝ} (ha : 0 < a) :
    Real.log a - 1 / a ≤ gammaLogDeriv a ∧ gammaLogDeriv a ≤ Real.log a := by
  let G := fun x => Real.log (Real.Gamma x)
  have ha1 : 0 < a + 1 := by positivity
  have hs : slope G a (a + 1) = Real.log a := by
    simp only [slope, G, vsub_eq_sub, smul_eq_mul]
    rw [Real.Gamma_add_one ha.ne', Real.log_mul ha.ne' (Real.Gamma_pos_of_pos ha).ne']
    ring_nf
  have hl := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt (show a ∈ Ioi 0 from ha)
    (show a + 1 ∈ Ioi 0 from ha1) (show a < a + 1 by linarith) (hasDerivAt_log_gamma ha1)
  have hu := Real.convexOn_log_Gamma.le_slope_of_hasDerivAt (show a ∈ Ioi 0 from ha)
    (show a + 1 ∈ Ioi 0 from ha1) (show a < a + 1 by linarith) (hasDerivAt_log_gamma ha)
  change slope G a (a + 1) ≤ _ at hl
  change _ ≤ slope G a (a + 1) at hu
  rw [hs, gammaLogDeriv_add_one ha] at hl
  rw [hs] at hu
  exact ⟨by linarith, hu⟩

private theorem gamma_log_density_unit {a : ℝ} (ha : 0 < a) :
    (fun x => (gammaPDF a 1 x).toReal * Real.log x) =
      (Ioi 0).indicator (fun x => (Real.Gamma a)⁻¹ * (x ^ (a - 1) * (Real.log x * Real.exp (-x)))) := by
  funext x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · simp [gammaPDF_of_neg hx, hx.not_gt, Set.indicator]
  · simp
  · rw [Set.indicator_of_mem (show x ∈ Ioi 0 from hx)]
    change (ENNReal.ofReal (gammaPDFReal a 1 x)).toReal * Real.log x = _
    rw [ENNReal.toReal_ofReal (gammaPDFReal_pos ha one_pos hx).le]
    simp only [gammaPDFReal, ite_eq_left hx.le, Real.one_rpow, one_mul]
    ring

/-- The absolute logarithmic moment of a positive-shape unit-rate Gamma is finite. -/
theorem integrable_log_gammaMeasure_unit {a : ℝ} (ha : 0 < a) :
    Integrable Real.log (gammaMeasure a 1) := by
  let f (x : ℝ) : ℂ := Complex.ofReal (Real.exp (-x))
  have hf : Continuous f := Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)
  have hfc : LocallyIntegrableOn f (Ioi (0 : ℝ)) volume :=
    hf.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : f =O[atTop] (fun x : ℝ => x ^ (-(a + 1))) := by
    rw [← isBigO_norm_left]
    simp_rw [f, Complex.norm_real, isBigO_norm_left]
    simpa only [neg_one_mul] using (isLittleO_exp_neg_mul_rpow_atTop zero_lt_one (-(a + 1))).isBigO
  have hbot : f =O[𝓝[>] (0 : ℝ)] (fun x : ℝ => x ^ (-(0 : ℝ))) := by
    simp_rw [neg_zero, Real.rpow_zero]
    refine isBigO_const_of_tendsto (?_ : Tendsto f _ (𝓝 (1 : ℂ))) one_ne_zero
    have hc : ContinuousWithinAt f (Ioi 0) (0 : ℝ) := hf.continuousWithinAt
    simpa only [ContinuousWithinAt, f, neg_zero, Real.exp_zero, Complex.ofReal_one] using hc
  have H := (mellin_hasDerivAt_of_isBigO_rpow (s := (a : ℂ)) hfc htop (by simp) hbot (by simpa)).1
  have H' : IntegrableOn (fun x : ℝ => x ^ (a - 1) * (Real.log x * Real.exp (-x))) (Ioi 0) := by
    have hR := Complex.reCLM.integrable_comp H
    refine hR.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    change (((x : ℂ) ^ (a - 1 : ℂ)) • (Real.log x • f x)).re = _
    simp only [f, Complex.real_smul, smul_eq_mul]
    have hcast : ((a : ℂ) - 1) = ((a - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, ← Complex.ofReal_cpow (le_of_lt hx)]
    simp only [← Complex.ofReal_mul, Complex.ofReal_re]
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a 1 x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integrable_withDensity_iff_integrable_smul₀' hm.aemeasurable ht]
  change Integrable (fun x => (gammaPDF a 1 x).toReal * Real.log x) volume
  rw [gamma_log_density_unit ha]
  exact (integrable_indicator_iff measurableSet_Ioi).2 (H'.const_mul _)

/-- A unit-rate Gamma logarithmic moment equals the logarithmic Gamma derivative. -/
theorem integral_log_gammaMeasure_unit {a : ℝ} (ha : 0 < a) :
    ∫ x, Real.log x ∂(gammaMeasure a 1) = gammaLogDeriv a := by
  have hm : Measurable (gammaPDF a 1) := (measurable_gammaPDFReal _ _).ennreal_ofReal
  have ht : ∀ᵐ x ∂(volume : Measure ℝ), gammaPDF a 1 x < ⊤ :=
    ae_of_all _ fun x => ENNReal.ofReal_lt_top
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm ht]
  simp only [smul_eq_mul, gamma_log_density_unit ha, integral_indicator measurableSet_Ioi,
    integral_const_mul]
  rw [gammaLogDeriv, (Real.hasDerivAt_Gamma_of_pos ha).deriv]
  ring

/-- The exact lower bound on a chi-square logarithmic moment used in the real sign entropy. -/
theorem integral_log_chiSq_ge {j : ℕ} (hj : 1 ≤ j) :
    Real.log j - 2 / j ≤ ∫ x, Real.log x ∂(gammaMeasure ((j : ℝ) / 2) (1 / 2)) := by
  have hj' : 0 < (j : ℝ) := by positivity
  have ha : 0 < (j : ℝ) / 2 := by positivity
  have h := (gammaLogDeriv_bounds ha).1
  have hscale :
      (gammaMeasure ((j : ℝ) / 2) 1).map (fun x => (2 : ℝ) * x) =
        gammaMeasure ((j : ℝ) / 2) (1 / 2) :=
    gammaMeasure_map_pos_mul ha one_pos (by norm_num)
  rw [← hscale, integral_map (by fun_prop) (by fun_prop)]
  let μ := gammaMeasure ((j : ℝ) / 2) 1
  letI : IsProbabilityMeasure μ := isProbabilityMeasure_gammaMeasure ha one_pos
  have hp : ∀ᵐ x ∂μ, 0 < x := by
    rw [ae_iff]
    simp only [not_lt]
    change μ (Iic 0) = 0
    change gammaMeasure ((j : ℝ) / 2) 1 (Iic 0) = 0
    rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_congr_set Iio_ae_eq_Iic.symm, lintegral_gammaPDF_of_nonpos le_rfl]
  have heq : (fun x => Real.log (2 * x)) =ᵐ[μ] (fun x => Real.log 2 + Real.log x) := by
    filter_upwards [hp] with x hx
    exact Real.log_mul (by norm_num) hx.ne'
  change Real.log j - 2 / j ≤ ∫ x, Real.log (2 * x) ∂μ
  rw [integral_congr_ae heq, integral_add (integrable_const _) (integrable_log_gammaMeasure_unit ha),
    integral_const, probReal_univ, one_smul, integral_log_gammaMeasure_unit ha]
  rw [Real.log_div hj'.ne' (by norm_num)] at h
  have ha' : 1 / ((j : ℝ) / 2) = 2 / j := by field_simp
  rw [ha'] at h
  linarith

theorem ae_pos_gammaMeasure (a r : ℝ) : ∀ᵐ x ∂gammaMeasure a r, 0 < x := by
  rw [ae_iff]
  simp only [not_lt]
  change gammaMeasure a r (Iic 0) = 0
  rw [gammaMeasure, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_congr_set Iio_ae_eq_Iic.symm, lintegral_gammaPDF_of_nonpos le_rfl]

/-- Integrability of the chi-square logarithm, using the exact rate scaling. -/
theorem integrable_log_chiSq {j : ℕ} (hj : 1 ≤ j) :
    Integrable Real.log (gammaMeasure ((j : ℝ) / 2) (1 / 2)) := by
  have hpos : 0 < ((j : ℝ) / 2) := by positivity
  have hscale :
      (gammaMeasure ((j : ℝ) / 2) 1).map (fun x => (2 : ℝ) * x) =
        gammaMeasure ((j : ℝ) / 2) (1 / 2) :=
    gammaMeasure_map_pos_mul hpos one_pos (by norm_num)
  haveI : IsProbabilityMeasure (gammaMeasure ((j : ℝ) / 2) 1) :=
    isProbabilityMeasure_gammaMeasure hpos one_pos
  rw [← hscale, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine ((integrable_const (Real.log 2)).add (integrable_log_gammaMeasure_unit hpos)).congr ?_
  filter_upwards [ae_pos_gammaMeasure ((j : ℝ) / 2) 1] with x hx
  exact (Real.log_mul (by norm_num) hx.ne').symm

/-- The log determinant expectation needed in the entropy bound for real square Gaussian designs. -/
theorem real_gaussian_log_abs_det_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {d : ℕ} (hd : 1 ≤ d) (b : OrthonormalBasis (Fin d) ℝ E) :
    let μ := Measure.pi (fun _ : Fin d => stdGaussian E)
    Integrable (fun f => Real.log |b.toBasis.det f|) μ ∧
      (d : ℝ) / 2 * Real.log d - (d : ℝ) / 2 - (1 + Real.log d) ≤
        ∫ f, Real.log |b.toBasis.det f| ∂μ := by
  intro μ
  let g (f : Fin d → E) := (b.toBasis.det f) ^ 2
  let p (w : Fin d → ℝ) := ∏ j, w j
  let γ (j : Fin d) := gammaMeasure (((j.val + 1 : ℕ) : ℝ) / 2) (1 / 2)
  let ν := Measure.pi γ
  haveI (j : Fin d) : IsProbabilityMeasure (γ j) := isProbabilityMeasure_gammaMeasure (by
    change 0 < (((j.val + 1 : ℕ) : ℝ) / 2)
    positivity) (by norm_num)
  have hμ : μ.map g = ν.map p := real_gaussian_det_sq_law b
  have hp : Measurable p := by fun_prop
  have hg : Measurable g := by
    have heq : g = fun f => ∏ j, ‖gramSchmidt ℝ f j‖ ^ 2 := by
      funext f
      have H := norm_det_eq_prod_gramSchmidt b f
      simp only [Real.norm_eq_abs] at H
      change (b.toBasis.det f) ^ 2 = _
      rw [← sq_abs, H, Finset.prod_pow]
    rw [heq]
    exact Finset.measurable_prod _ fun j _ => (measurable_gramSchmidt_fin j).norm.pow_const 2
  have hpos : ∀ᵐ w ∂ν, ∀ j, 0 < w j := by
    rw [ae_all_iff]
    intro j
    apply ae_of_ae_map (measurable_pi_apply j).aemeasurable
    rw [(measurePreserving_eval γ j).map_eq]
    exact ae_pos_gammaMeasure _ _
  have hlogProd : (fun w => Real.log (p w)) =ᵐ[ν] fun w => ∑ j, Real.log (w j) := by
    filter_upwards [hpos] with w hw
    exact Real.log_prod (fun j _ => (hw j).ne')
  have hi (j : Fin d) : Integrable (fun w : Fin d → ℝ => Real.log (w j)) ν :=
    (measurePreserving_eval γ j).integrable_comp_of_integrable
      (integrable_log_chiSq (j := j.val + 1) (by omega))
  have hiP : Integrable (fun w => Real.log (p w)) ν :=
    (integrable_finsetSum _ (fun j _ => hi j)).congr hlogProd.symm
  have hiG : Integrable (fun f => Real.log (g f)) μ := by
    change Integrable (Real.log ∘ g) μ
    rw [← integrable_map_measure (by fun_prop : AEStronglyMeasurable Real.log (μ.map g)) hg.aemeasurable,
      hμ, integrable_map_measure (by fun_prop : AEStronglyMeasurable Real.log (ν.map p)) hp.aemeasurable]
    exact hiP
  have hlog (f : Fin d → E) : Real.log |b.toBasis.det f| = (1 / 2 : ℝ) * Real.log (g f) := by
    dsimp [g]
    rw [Real.log_abs, Real.log_pow]
    ring
  constructor
  · simpa only [hlog] using hiG.const_mul (1 / 2 : ℝ)
  have hE : (∫ f, Real.log (g f) ∂μ) = ∑ j : Fin d, ∫ y, Real.log y ∂γ j := by
    calc
      _ = ∫ y, Real.log y ∂μ.map g := (integral_map hg.aemeasurable (by fun_prop)).symm
      _ = ∫ y, Real.log y ∂ν.map p := by rw [hμ]
      _ = ∫ w, Real.log (p w) ∂ν := integral_map hp.aemeasurable (by fun_prop)
      _ = ∫ w, ∑ j, Real.log (w j) ∂ν := integral_congr_ae hlogProd
      _ = _ := by
        rw [integral_finsetSum _ (fun j _ => hi j)]
        apply Finset.sum_congr rfl
        intro j _
        calc
          _ = ∫ y, Real.log y ∂ν.map (Function.eval j) :=
            (integral_map (measurable_pi_apply j).aemeasurable (by fun_prop)).symm
          _ = _ := by rw [(measurePreserving_eval γ j).map_eq]
  have hLo : (∑ j : Fin d, (Real.log (j.val + 1 : ℕ) - 2 / ((j.val + 1 : ℕ) : ℝ))) ≤
      ∑ j : Fin d, ∫ y, Real.log y ∂γ j :=
    Finset.sum_le_sum fun j _ => integral_log_chiSq_ge (by omega)
  have hfact : (∑ j : Fin d, Real.log (j.val + 1 : ℕ)) = Real.log (d.factorial : ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range d, Real.log ((j + 1 : ℕ) : ℝ) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => Real.log ((j + 1 : ℕ) : ℝ)) d
      _ = _ := by simpa only [Nat.cast_add, Nat.cast_one] using Real.sum_log_add_one_eq_log_factorial d
  have hharm : (∑ j : Fin d, ((j.val + 1 : ℕ) : ℝ)⁻¹) = (harmonic d : ℝ) := by
    calc
      _ = ∑ j ∈ Finset.range d, (((j + 1 : ℕ) : ℝ))⁻¹ :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ => (((j + 1 : ℕ) : ℝ))⁻¹) d
      _ = _ := by rw [harmonic, Rat.cast_sum]; push_cast; rfl
  have hf : (d : ℝ) * Real.log d - d ≤ Real.log (d.factorial : ℝ) := by
    have hi := Stirling.le_log_factorial_stirling (show d ≠ 0 by omega)
    have h₁ : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast hd)
    have h₂ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith
  have hh := harmonic_le_one_add_log d
  simp only [Finset.sum_sub_distrib, div_eq_mul_inv, ← Finset.mul_sum, hfact, hharm] at hLo
  simp_rw [hlog]
  rw [integral_const_mul, hE]
  linarith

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
