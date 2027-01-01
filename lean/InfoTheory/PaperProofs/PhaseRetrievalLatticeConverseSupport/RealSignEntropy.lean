import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealHalfNormalReference
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianLogDeterminant
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealGaussianEnergyMoments
import InfoTheory.PaperProofs.PhaseRetrievalLatticeConverseSupport.RealRecoveryOperational
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.EReal.Lemmas

open MeasureTheory ProbabilityTheory Matrix Set Filter Asymptotics Function Module
open scoped ENNReal Topology RealInnerProductSpace

namespace InfoTheory.PaperProofs.PhaseRetrievalLatticeConverse

/-- The entropy bound before averaging over the real Gaussian sensing design. -/
theorem real_folded_conditional_sign_entropy_fixed {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (hSignal : Integrable (@realEnergy d) (stdRealGaussianVec d))
    (hSensing : Integrable (fun x => realEnergy (A *ᵥ x)) (stdRealGaussianVec d)) :
    (d : ℝ) * Real.log 2 - (d : ℝ) / 2 * Real.log d + Real.log |A.det| +
        (∫ x, realEnergy x ∂stdRealGaussianVec d) / 2 -
        (∫ x, realEnergy (A *ᵥ x) ∂stdRealGaussianVec d) / (2 * (d : ℝ)) ≤
      realFoldedConditionalSignEntropy A := by
  let ν : Measure (Fin d → ℝ) := volume.restrict (realMagnitudeOrthant d)
  let νprod := ν.prod (Measure.count : Measure (Fin d → Fin 2))
  let μ := stdRealGaussianVec d
  let H := fun x => realMagnitudeSign (A *ᵥ x)
  let p (v : (Fin d → ℝ) × (Fin d → Fin 2)) := realFoldedDensity A v.1 v.2
  let q := @realHalfNormalDensity d
  let ell (v : (Fin d → ℝ) × (Fin d → Fin 2)) := Real.log (p v / q v.1)
  let c := -(d : ℝ) * Real.log 2 + (d : ℝ) / 2 * Real.log d - Real.log |A.det|
  have hH : Measurable H := measurable_realMagnitudeSign.comp
    (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  have hW : μ.map H = νprod.withDensity (fun v => ENNReal.ofReal (p v)) :=
    stdRealGaussianVec_map_folded_density A hA
  have hp₀ (v : (Fin d → ℝ) × (Fin d → Fin 2)) : 0 < p v := realFoldedDensity_pos A hA v.1 v.2
  have hq₀ (a : Fin d → ℝ) : 0 < q a := realHalfNormalDensity_pos hd a
  have hp : Measurable p := by
    have h := (measurable_realFoldedDensity A).ennreal_toReal
    simpa only [p, ENNReal.toReal_ofReal (le_of_lt (hp₀ _))] using h
  have hq : Measurable q := by unfold q realHalfNormalDensity realEnergy; fun_prop
  have hell : Measurable ell := (hp.div (hq.comp measurable_fst)).log
  haveI hProdp : IsProbabilityMeasure (μ.map H) := (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  have hpMass : ∫⁻ v, ENNReal.ofReal (p v) ∂νprod = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hW, measure_univ]
  have hqMass : ∫⁻ a, ENNReal.ofReal (q a) ∂ν = 1 := by
    haveI := isProbabilityMeasure_realHalfNormalReference hd
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ]
    exact measure_univ (μ := realHalfNormalReference d)
  have hIp : Integrable p νprod := by
    refine ⟨hp.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (hp₀ y).le), hpMass]
    exact ENNReal.one_lt_top
  have hIq : Integrable q ν := by
    refine ⟨hq.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y => (hq₀ y).le), hqMass]
    exact ENNReal.one_lt_top
  have hIM : Integrable (fun a => ∑ s, realFoldedDensity A a s) ν := by
    simpa only [integral_count, p] using hIp.integral_prod_left
  have hmass : (∫ a, ∑ s, realFoldedDensity A a s ∂ν) = ∫ a, q a ∂ν := by
    calc
      _ = ∫ a, (∫ s, p (a,s) ∂Measure.count) ∂ν := by simp only [integral_count, p]
      _ = ∫ v, p v ∂νprod := (integral_prod p hIp).symm
      _ = _ := by
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun v => (hp₀ v).le) hp.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => (hq₀ a).le) hq.aestronglyMeasurable,
          hpMass, hqMass]
  have hFormula (x : Fin d → ℝ) : ell (H x) = c - realEnergy x / 2 +
      realEnergy (A *ᵥ x) / (2 * (d : ℝ)) := real_folded_log_density_ratio hd A hA x
  have hILraw : Integrable (fun x => ell (H x)) μ := by
    simp_rw [hFormula]
    exact ((integrable_const c).sub (hSignal.div_const 2)).add (hSensing.div_const _)
  have hIL : Integrable ell (νprod.withDensity (fun v => ENNReal.ofReal (p v))) := by
    rw [← hW, integrable_map_measure hell.aestronglyMeasurable hH.aemeasurable]
    exact hILraw
  have hILdens : Integrable (fun v => p v * ell v) νprod := by
    rw [integrable_withDensity_iff_integrable_smul₀' hp.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hIL
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (le_of_lt (hp₀ _))] using hIL
  have hILsum : Integrable (fun a => ∑ s, p (a,s) * ell (a,s)) ν := by
    simpa only [integral_count] using hILdens.integral_prod_left
  have hBound := foldedConditionalSignEntropy_ge_neg_expected_log_ratio ν
    (fun s a => p (a,s)) q (fun s => hp.comp (measurable_id.prodMk measurable_const))
    (fun s a => hp₀ (a,s)) hq₀ hIM hIq hmass hILsum
  have hRatioInt : (∫ a, ∑ s, p (a,s) * ell (a,s) ∂ν) = ∫ x, ell (H x) ∂μ := by
    calc
      _ = ∫ a, (∫ s, p (a,s) * ell (a,s) ∂Measure.count) ∂ν := by simp only [integral_count]
      _ = ∫ v, p v * ell v ∂νprod := (integral_prod _ hILdens).symm
      _ = ∫ v, ell v ∂νprod.withDensity (fun v => ENNReal.ofReal (p v)) := by
        rw [integral_withDensity_eq_integral_toReal_smul hp.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
        exact integral_congr_ae (ae_of_all _ fun v => by
          simp only [smul_eq_mul, ENNReal.toReal_ofReal (hp₀ v).le])
      _ = ∫ x, ell (H x) ∂μ := by
        rw [← hW]
        exact integral_map hH.aemeasurable hell.aestronglyMeasurable
  change -(∫ a, ∑ s, p (a,s) * ell (a,s) ∂ν) ≤ realFoldedConditionalSignEntropy A at hBound
  rw [hRatioInt] at hBound
  simp_rw [hFormula] at hBound
  let X (x : Fin d → ℝ) := realEnergy x / 2
  let Y (x : Fin d → ℝ) := realEnergy (A *ᵥ x) / (2 * (d : ℝ))
  have hX : Integrable X μ := hSignal.div_const _
  have hY : Integrable Y μ := hSensing.div_const _
  have hExp : (∫ x, c - X x + Y x ∂μ) =
      c - (∫ x, realEnergy x ∂μ) / 2 + (∫ x, realEnergy (A *ᵥ x) ∂μ) / (2 * (d : ℝ)) := by
    calc
      _ = (∫ x, c - X x ∂μ) + ∫ x, Y x ∂μ :=
        integral_add ((integrable_const c).sub hX) hY
      _ = _ := by
        rw [integral_sub (integrable_const c) hX, integral_const, probReal_univ, one_smul]
        simp only [X, Y, integral_div]
  change -(∫ x, c - X x + Y x ∂μ) ≤ _ at hBound
  rw [hExp] at hBound
  dsimp only [c, μ] at hBound
  linarith

/-- A finite uniform bound for the conditional entropy is enough to integrate it over the design. -/
theorem real_folded_conditional_sign_entropy_bounds {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    0 ≤ realFoldedConditionalSignEntropy A ∧ realFoldedConditionalSignEntropy A ≤ (2 : ℝ)^d := by
  let ν : Measure (Fin d → ℝ) := volume.restrict (realMagnitudeOrthant d)
  let νprod := ν.prod (Measure.count : Measure (Fin d → Fin 2))
  let p (v : (Fin d → ℝ) × (Fin d → Fin 2)) := realFoldedDensity A v.1 v.2
  let M (a : Fin d → ℝ) := ∑ s, p (a,s)
  let H (a : Fin d → ℝ) := ∑ s, p (a,s) * Real.log (M a / p (a,s))
  have hp (v : (Fin d → ℝ) × (Fin d → Fin 2)) : 0 < p v := realFoldedDensity_pos A hA _ _
  have hpm : Measurable p := by
    simpa only [p, ENNReal.toReal_ofReal (le_of_lt (hp _))] using
      (measurable_realFoldedDensity A).ennreal_toReal
  have hW : (stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x)) =
      νprod.withDensity (fun v => ENNReal.ofReal (p v)) := stdRealGaussianVec_map_folded_density A hA
  have hMap : Measurable (fun x => realMagnitudeSign (A *ᵥ x)) :=
    measurable_realMagnitudeSign.comp (Matrix.toLin' A).continuous_of_finiteDimensional.measurable
  haveI : IsProbabilityMeasure ((stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))) :=
    (Measure.isProbabilityMeasure_map_iff hMap.aemeasurable).2 inferInstance
  have hMass : ∫⁻ v, ENNReal.ofReal (p v) ∂νprod = 1 := by
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hW, measure_univ]
  have hIp : Integrable p νprod := by
    refine ⟨hpm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun v => (hp v).le), hMass]
    exact ENNReal.one_lt_top
  have hIM : Integrable M ν := by simpa only [M, integral_count] using hIp.integral_prod_left
  have hM1 : (∫ a, M a ∂ν) = 1 := by
    calc
      _ = ∫ a, (∫ s, p (a,s) ∂Measure.count) ∂ν := by simp only [integral_count, M]
      _ = ∫ v, p v ∂νprod := (integral_prod p hIp).symm
      _ = _ := by rw [integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun v => (hp v).le) hpm.aestronglyMeasurable, hMass, ENNReal.toReal_one]
  have hLe (a : Fin d → ℝ) (s : Fin d → Fin 2) : p (a,s) ≤ M a :=
    Finset.single_le_sum (f := fun s => p (a,s)) (fun t _ => (hp (a,t)).le) (Finset.mem_univ s)
  have hPos (a : Fin d → ℝ) : 0 < M a := (hp (a,0)).trans_le (hLe a 0)
  have hNonneg (a : Fin d → ℝ) : 0 ≤ H a := by
    apply Finset.sum_nonneg
    intro s _
    exact mul_nonneg (hp (a,s)).le (Real.log_nonneg ((le_div_iff₀ (hp (a,s))).2 (by simpa using hLe a s)))
  have hUp (a : Fin d → ℝ) : H a ≤ (2 : ℝ)^d * M a := by
    calc
      _ ≤ ∑ _ : Fin d → Fin 2, M a := by
        apply Finset.sum_le_sum
        intro s _
        have H₀ := Real.log_le_sub_one_of_pos (div_pos (hPos a) (hp (a,s)))
        have H₁ := mul_le_mul_of_nonneg_left H₀ (hp (a,s)).le
        have hc : p (a,s) * (M a / p (a,s) - 1) = M a - p (a,s) := by
          field_simp [(hp (a,s)).ne']
        rw [hc] at H₁
        linarith [hp (a,s)]
      _ = _ := by simp [nsmul_eq_mul]
  change 0 ≤ ∫ a, H a ∂ν ∧ (∫ a, H a ∂ν) ≤ _
  refine ⟨integral_nonneg hNonneg, ?_⟩
  have Hb := integral_mono_of_nonneg (ae_of_all _ hNonneg) (hIM.const_mul ((2 : ℝ)^d))
    (ae_of_all _ hUp)
  rw [integral_const_mul, hM1, mul_one] at Hb
  exact Hb

/-- Gaussian matrix determinant as the determinant of its transposed row family in the Euclidean basis. -/
theorem realSensingMatrix_det_eq_basis_det {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d)) :
    (realSensingMatrix a).det = (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.det a := by
  rw [Basis.det_apply, ← Matrix.det_transpose (realSensingMatrix a)]
  rfl

/-- Gaussian sensing designs are invertible almost surely at square aspect ratio. -/
theorem ae_real_gaussian_sensing_det_ne_zero (d : ℕ) :
    let E := EuclideanSpace ℝ (Fin d)
    ∀ᵐ a ∂Measure.pi (fun _ : Fin d => stdGaussian E), (realSensingMatrix a).det ≠ 0 := by
  intro E
  let ν : Measure (Fin d → E) := Measure.pi fun _ => stdGaussian E
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let γ (j : Fin d) := gammaMeasure (((j.val+1 : ℕ) : ℝ) / 2) (1 / 2)
  haveI (j : Fin d) : IsProbabilityMeasure (γ j) := isProbabilityMeasure_gammaMeasure
    (by change 0 < (((j.val + 1 : ℕ) : ℝ) / 2); positivity) (by norm_num)
  let p (w : Fin d → ℝ) := ∏ j, w j
  let g (a : Fin d → E) := (realSensingMatrix a).det ^ 2
  have hLaw : ν.map g = (Measure.pi γ).map p := by
    simpa only [g, realSensingMatrix_det_eq_basis_det] using real_gaussian_det_sq_law b
  have hg : Measurable g := by
    have hA : Continuous (@realSensingMatrix d d) := by unfold realSensingMatrix; fun_prop
    exact (hA.matrix_det.measurable.pow_const 2)
  have hp : Measurable p := by dsimp [p]; fun_prop
  have hW : ∀ᵐ w ∂Measure.pi γ, ∀ j, 0 < w j := by
    rw [ae_all_iff]
    intro j
    have He := measurePreserving_eval γ j
    exact ae_of_ae_map He.measurable.aemeasurable (by rw [He.map_eq]; exact ae_pos_gammaMeasure _ _)
  have hp₀ : ∀ᵐ u ∂(Measure.pi γ).map p, 0 < u := by
    apply (ae_map_iff hp.aemeasurable measurableSet_Ioi).2
    filter_upwards [hW] with w hw
    exact Finset.prod_pos (fun j _ => hw j)
  have hg₀ : ∀ᵐ a ∂ν, 0 < g a := ae_of_ae_map hg.aemeasurable (hLaw.symm ▸ hp₀)
  filter_upwards [hg₀] with a ha
  intro hn
  change 0 < (realSensingMatrix a).det ^ 2 at ha
  simp [hn] at ha

private theorem measurable_realMatrix_inv {d : ℕ} : Measurable (fun A : Matrix (Fin d) (Fin d) ℝ => A⁻¹) := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv]
  exact continuous_id.matrix_det.measurable.inv.smul continuous_id.matrix_adjugate.measurable

theorem measurable_real_folded_conditional_entropy {d : ℕ} :
    Measurable (@realFoldedConditionalSignEntropy d) := by
  let Ω := Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ)
  have hrow (s : Fin d → Fin 2) :
      Measurable (fun p : Ω => realFoldedDensity p.1 p.2 s) := by
    have hx : Measurable (fun p : Ω => p.1⁻¹ *ᵥ fun i => realSignValue (s i) * p.2 i) := by
      have hinv : Measurable (fun p : Ω => p.1⁻¹) := measurable_realMatrix_inv.comp measurable_fst
      have hsign : Measurable (fun p : Ω => fun i => realSignValue (s i) * p.2 i) :=
        Measurable.of_eval fun i => ((measurable_pi_apply i).comp measurable_snd).const_mul _
      have hm : Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) => p.1 *ᵥ p.2) := by
        change Continuous (fun p : Matrix (Fin d) (Fin d) ℝ × (Fin d → ℝ) =>
          fun i => ∑ j, p.1 i j * p.2 j)
        fun_prop
      exact hm.measurable.comp (hinv.prodMk hsign)
    have h := hx
    unfold realFoldedDensity realEnergy
    have hdet : Measurable (fun p : Ω => p.1.det) := continuous_id.matrix_det.measurable.comp measurable_fst
    fun_prop
  have hM : Measurable (fun p : Ω => ∑ s, realFoldedDensity p.1 p.2 s) :=
    Finset.measurable_sum _ fun s _ => hrow s
  have hH : Measurable (fun p : Ω =>
      ∑ s, realFoldedDensity p.1 p.2 s *
        Real.log ((∑ t, realFoldedDensity p.1 p.2 t) / realFoldedDensity p.1 p.2 s)) :=
    Finset.measurable_sum _ fun s _ => (hrow s).mul ((hM.div (hrow s)).log)
  exact hH.stronglyMeasurable.integral_prod_right'.measurable


/-- Exact second moments in the Cartesian signal coordinates used by the density proof. -/
theorem real_folded_signal_sensing_moments {d : ℕ} (a : Fin d → EuclideanSpace ℝ (Fin d)) :
    let A := realSensingMatrix a
    let μ := stdRealGaussianVec d
    Integrable (@realEnergy d) μ ∧ (∫ x, realEnergy x ∂μ) = d ∧
      Integrable (fun x => realEnergy (A *ᵥ x)) μ ∧
        (∫ x, realEnergy (A *ᵥ x) ∂μ) = ∑ i, ‖a i‖^2 := by
  intro A μ
  let lift : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) := WithLp.toLp 2
  have hmap : μ.map lift = stdGaussian (EuclideanSpace ℝ (Fin d)) := map_pi_eq_stdGaussian
  have hl : Measurable lift := by dsimp [lift]; fun_prop
  let E := EuclideanSpace ℝ (Fin d)
  let X (z : E) := ‖z‖^2
  let Y (z : E) := ‖realSensingMap a z‖^2
  have hX := stdGaussian_real_norm_sq_integrable_mean d
  have hY := real_sensing_sq_integrable_mean a
  have hmp : MeasurePreserving lift μ (stdGaussian E) := ⟨hl, hmap⟩
  have hx : realEnergy = X ∘ lift :=
    funext (fun z => (norm_toLp_sq_eq_realEnergy z).symm)
  have hy : (fun z => realEnergy (A *ᵥ z)) = Y ∘ lift := by
    funext z
    change realEnergy (A *ᵥ z) = ‖((realSensingMap a).toLinearMap) (lift z)‖^2
    rw [← realSensingMatrix_toEuclideanLin]
    exact (norm_toLp_sq_eq_realEnergy (A *ᵥ z)).symm
  rw [hy,hx]
  refine ⟨hmp.integrable_comp_of_integrable hX.1, ?_,
    hmp.integrable_comp_of_integrable hY.1, ?_⟩
  · calc
      _ = ∫ y, X y ∂μ.map lift :=
        (integral_map hl.aemeasurable (by fun_prop)).symm
      _ = _ := by rw [hmap]; exact hX.2
  · calc
      _ = ∫ y, Y y ∂μ.map lift :=
        (integral_map hl.aemeasurable (by fun_prop)).symm
      _ = _ := by rw [hmap]; exact hY.2

/-- Real Gaussian conditional sign entropy, at the manuscript's square-design boundary. -/
theorem real_gaussian_sign_entropy_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    (d : ℝ) * Real.log 2 - (d : ℝ) / 2 - (1 + Real.log d) ≤
      ∫ a, realFoldedConditionalSignEntropy (realSensingMatrix a) ∂ν := by
  intro E ν
  let H := fun a : Fin d → E => realFoldedConditionalSignEntropy (realSensingMatrix a)
  let L := fun a : Fin d → E => Real.log |(realSensingMatrix a).det|
  let W := fun a : Fin d → E => ∑ i, ‖a i‖^2
  let c : ℝ := (d : ℝ) * Real.log 2 - (d : ℝ) / 2 * Real.log d + (d : ℝ) / 2
  have hm : 0 < (d : ℝ) := by positivity
  have hD := real_gaussian_log_abs_det_bound hd (EuclideanSpace.basisFun (Fin d) ℝ)
  simp_rw [← realSensingMatrix_det_eq_basis_det] at hD
  have hW := real_gaussian_design_row_energy_mean d
  have hA := ae_real_gaussian_sensing_det_ne_zero d
  have hHmeas : Measurable H :=
    measurable_real_folded_conditional_entropy.comp (by unfold realSensingMatrix; fun_prop)
  have hH : Integrable H ν := by
    apply (integrable_const ((2 : ℝ)^d)).mono' hHmeas.aestronglyMeasurable
    filter_upwards [hA] with a ha
    have hb := real_folded_conditional_sign_entropy_bounds (d := d) (realSensingMatrix a) ha
    simpa only [H, Real.norm_of_nonneg hb.1] using hb.2
  have hPt : (fun a => c + L a - W a / (2 * (d : ℝ))) ≤ᵐ[ν] H := by
    filter_upwards [hA] with a ha
    obtain ⟨hXi, hX, hYi, hY⟩ := real_folded_signal_sensing_moments a
    have H₀ := real_folded_conditional_sign_entropy_fixed (d := d) (by omega) (realSensingMatrix a) ha hXi hYi
    rw [hX, hY] at H₀
    simpa only [H,L,W,c, add_right_comm] using H₀
  have hLeft : Integrable (fun a => c + L a) ν := (integrable_const _).add hD.1
  have hRight : Integrable (fun a => W a / (2 * (d : ℝ))) ν := hW.1.div_const _
  have hComp := integral_mono_ae (hLeft.sub hRight) hH hPt
  change (∫ a, c + L a - W a / (2 * (d : ℝ)) ∂ν) ≤ (∫ a, H a ∂ν) at hComp
  rw [integral_sub hLeft hRight, integral_add (integrable_const _) hD.1, integral_const, probReal_univ, one_smul,
    integral_div, hW.2] at hComp
  change _ ≤ ∫ a, H a ∂ν
  refine le_trans ?_ hComp
  dsimp [c,L]
  have hs : ((d : ℝ)^2) / (2 * (d : ℝ)) = (d : ℝ) / 2 := by field_simp
  rw [hs]
  linarith [hD.2]

/-- Sign entropy in bits per coordinate, expressed as an eventual finite-dimensional lower bound. -/
theorem real_gaussian_sign_entropy_bits_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop,
      let E := EuclideanSpace ℝ (Fin d)
      let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
      1 - 1 / (2 * Real.log 2) - ε ≤
        (∫ a, realFoldedConditionalSignEntropy (realSensingMatrix a) ∂ν) /
          ((d : ℝ) * Real.log 2) := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsmall : Tendsto (fun d : ℕ => (1 + Real.log d) / (d : ℝ)) atTop (𝓝 0) := by
    have hone : Tendsto (fun d : ℕ => (1 : ℝ) / d) atTop (𝓝 0) := by
      simp only [one_div]
      change Tendsto ((fun x : ℝ => x⁻¹) ∘ (fun n : ℕ => (n : ℝ))) atTop (𝓝 0)
      exact (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        tendsto_natCast_atTop_atTop
    have H := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun d : ℕ => (d : ℝ)) atTop atTop)
    simpa only [Function.comp_apply, id_eq, ← add_div, zero_add] using hone.add H
  filter_upwards [eventually_ge_atTop (1 : ℕ), hsmall.eventually_lt_const (mul_pos hε hlog)] with d hd herr
  simp only
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply (le_div_iff₀ (mul_pos hdR hlog)).2
  have H := real_gaussian_sign_entropy_lower_bound hd
  have herr' := (div_lt_iff₀ hdR).1 herr
  refine le_trans ?_ H
  have he : (1 - 1 / (2 * Real.log 2) - ε) * ((d : ℝ) * Real.log 2) =
      (d : ℝ) * Real.log 2 - (d : ℝ) / 2 - ε * Real.log 2 * d := by
    field_simp [hlog.ne']
  rw [he]
  linarith

/-- A strict rational lower bound on the asymptotic rate in the real converse. -/
theorem real_gaussian_sign_entropy_rate_decimal :
    (0.27865 : ℝ) < 1 - 1 / (2 * Real.log 2) := by
  have hp : 0 < 2 * Real.log 2 := by positivity
  have hlt : 1 / (2 * Real.log 2) < 1 - (0.27865 : ℝ) := by
    apply (div_lt_iff₀ hp).2
    linarith [Real.log_two_gt_d9]
  linarith

/-- The actual magnitude marginal is the sum of the signed folded densities.
Together with the signed posterior identity, this identifies the finite
conditional sign probabilities relative to the observed magnitudes. -/
theorem stdRealGaussianVec_magnitude_marginal_density {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    ((stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))).map Prod.fst =
      (volume.restrict (realMagnitudeOrthant d)).withDensity
        (fun a => ENNReal.ofReal (∑ s : Fin d → Fin 2, realFoldedDensity A a s)) := by
  classical
  let F := Fin d → ℝ
  let S := Fin d → Fin 2
  let ν : Measure F := volume.restrict (realMagnitudeOrthant d)
  let f (z : F × S) := ENNReal.ofReal (realFoldedDensity A z.1 z.2)
  let M (a : F) := ENNReal.ofReal (∑ s : S, realFoldedDensity A a s)
  have hf : Measurable f := measurable_realFoldedDensity A
  rw [stdRealGaussianVec_map_folded_density A hA]
  change ((ν.prod Measure.count).withDensity f).map Prod.fst = ν.withDensity M
  ext U hU
  rw [Measure.map_apply measurable_fst hU, withDensity_apply _ (hU.preimage measurable_fst),
    withDensity_apply _ hU, ← lintegral_indicator (hU.preimage measurable_fst),
    ← lintegral_indicator hU]
  have h : AEMeasurable ((Prod.fst ⁻¹' U).indicator f) (ν.prod Measure.count) :=
    (hf.indicator (hU.preimage measurable_fst)).aemeasurable
  rw [lintegral_prod _ h]
  apply lintegral_congr fun a => ?_
  by_cases ha : a ∈ U
  · have hslice (s : S) : (Prod.fst ⁻¹' U).indicator f (a,s) = f (a,s) := by simp [ha]
    simp only [hslice, Set.indicator_of_mem ha, lintegral_count, tsum_fintype, f, M]
    exact (ENNReal.ofReal_sum_of_nonneg (fun s _ => (realFoldedDensity_pos A hA a s).le)).symm
  · have hslice (s : S) : (Prod.fst ⁻¹' U).indicator f (a,s) = 0 := by simp [ha]
    simp only [hslice, lintegral_zero, Set.indicator_of_notMem ha]

/-- Conditional Shannon entropy is the expected entropy of the normalized
signed densities under their marginal law. -/
theorem real_folded_conditional_sign_entropy_posterior {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) :
    let ν := ((stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))).map Prod.fst
    let posterior (a : Fin d → ℝ) (s : Fin d → Fin 2) :=
      realFoldedDensity A a s / (∑ t : Fin d → Fin 2, realFoldedDensity A a t)
    realFoldedConditionalSignEntropy A =
      ∫ a, ∑ s, -(posterior a s * Real.log (posterior a s)) ∂ν := by
  classical
  intro ν posterior
  let F := Fin d → ℝ
  let S := Fin d → Fin 2
  let p (a : F) (s : S) := realFoldedDensity A a s
  let m (a : F) := ∑ t : S, p a t
  have hp (a : F) (s : S) : 0 < p a s := realFoldedDensity_pos A hA a s
  have hm (a : F) : 0 < m a :=
    Finset.sum_pos (fun t _ => hp a t) Finset.univ_nonempty
  have hMeas (s : S) : Measurable (fun a : F => p a s) := by
    have h := ((measurable_realFoldedDensity A).comp
      (measurable_id.prodMk (measurable_const : Measurable (fun _ : F => s)))).ennreal_toReal
    have he : (fun a => (ENNReal.ofReal (p a s)).toReal) = fun a => p a s :=
      funext fun a => ENNReal.toReal_ofReal (hp a s).le
    exact he ▸ h
  have hmMeas : Measurable m := Finset.measurable_sum _ fun s _ => hMeas s
  have hF (a : F) : ∑ s, p a s * Real.log (m a / p a s) =
      m a * ∑ s, -(posterior a s * Real.log (posterior a s)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    change p a s * Real.log (m a / p a s) =
      m a * -(p a s / m a * Real.log (p a s / m a))
    rw [← inv_div, Real.log_inv]
    field_simp [(hm a).ne']
  change (∫ a : F, ∑ s, p a s * Real.log (m a / p a s) ∂volume.restrict (realMagnitudeOrthant d)) = _
  rw [show ν = (volume.restrict (realMagnitudeOrthant d)).withDensity
    (fun a => ENNReal.ofReal (m a)) from stdRealGaussianVec_magnitude_marginal_density A hA,
    integral_withDensity_eq_integral_toReal_smul hmMeas.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun a => by
    simpa only [smul_eq_mul, ENNReal.toReal_ofReal (hm a).le] using hF a)

/-- Euclidean-space Gaussian sensing rows have the independent scalar
Gaussian entry law when expressed in the observation coordinates. -/
theorem real_gaussian_sensing_matrix_law (m d : ℕ) :
    (Measure.pi (fun _ : Fin m => stdGaussian (EuclideanSpace ℝ (Fin d)))).map
        (@realSensingMatrix m d) = stdRealGaussianMat m d := by
  let E := EuclideanSpace ℝ (Fin d)
  let pack : (Fin d → ℝ) → E := WithLp.toLp 2
  let unpack : E → Fin d → ℝ := WithLp.ofLp
  have hpack : Measurable pack := by dsimp [pack]; fun_prop
  have hunpack : Measurable unpack := by dsimp [unpack]; fun_prop
  have hlaw : (stdRealGaussianVec d).map pack = stdGaussian E := map_pi_eq_stdGaussian
  have hrow : (stdGaussian E).map unpack = stdRealGaussianVec d := by
    rw [← hlaw, Measure.map_map hunpack hpack]
    have he : unpack ∘ pack = id := funext fun x => WithLp.ofLp_toLp 2 x
    rw [he, Measure.map_id]
  exact (measurePreserving_pi (fun _ : Fin m => stdGaussian E)
    (fun _ => stdRealGaussianVec d) (fun _ => ⟨hunpack, hrow⟩)).map_eq

/-- The finite-dimensional real sign-entropy inequality in the original
independent-entry matrix coordinates and in nats per signal coordinate. -/
theorem real_gaussian_sign_entropy_per_coordinate {d : ℕ} (hd : 1 ≤ d) :
    Real.log 2 - 1/2 - (1 + Real.log d) / (d : ℝ) ≤
      (∫ A, realFoldedConditionalSignEntropy A ∂stdRealGaussianMat d d) / (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  let ν : Measure (Fin d → E) := Measure.pi fun _ => stdGaussian E
  let f := @realSensingMatrix d d
  have hf : Measurable f := by unfold f realSensingMatrix; fun_prop
  have hH : AEStronglyMeasurable (@realFoldedConditionalSignEntropy d) (ν.map f) :=
    measurable_real_folded_conditional_entropy.aestronglyMeasurable
  have hi :
      (∫ A, realFoldedConditionalSignEntropy A ∂stdRealGaussianMat d d) =
      ∫ a, realFoldedConditionalSignEntropy (realSensingMatrix a) ∂ν := by
    rw [← real_gaussian_sensing_matrix_law]
    exact integral_map hf.aemeasurable hH
  rw [hi]
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  apply (le_div_iff₀ hdR).2
  have h := real_gaussian_sign_entropy_lower_bound hd
  calc
    _ = (d : ℝ) * Real.log 2 - (d : ℝ) / 2 - (1 + Real.log d) := by
      field_simp
    _ ≤ _ := h

/-- The manuscript's asymptotic lower bound in bits per coordinate. -/
theorem real_gaussian_sign_entropy_bits_liminf :
    ((1 - 1 / (2 * Real.log 2) : ℝ) : EReal) ≤
      Filter.liminf (fun d : ℕ =>
        let E := EuclideanSpace ℝ (Fin d)
        let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
        (((∫ a, realFoldedConditionalSignEntropy (realSensingMatrix a) ∂ν) /
          ((d : ℝ) * Real.log 2) : ℝ) : EReal)) atTop := by
  let c : ℝ := 1 - 1 / (2 * Real.log 2)
  let e (d : ℕ) : ℝ :=
    let E := EuclideanSpace ℝ (Fin d)
    let ν := Measure.pi (fun _ : Fin d => stdGaussian E)
    (∫ a, realFoldedConditionalSignEntropy (realSensingMatrix a) ∂ν) / ((d : ℝ) * Real.log 2)
  let L := Filter.liminf (fun d : ℕ => (e d : EReal)) atTop
  change (c : EReal) ≤ L
  have hLower (ε : ℝ) (hε : 0 < ε) : ((c - ε : ℝ) : EReal) ≤ L := by
    apply Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le (x := (⊤ : EReal)) atTop fun _ => le_top)
    filter_upwards [real_gaussian_sign_entropy_bits_eventually hε] with d hd
    exact_mod_cast (show c - ε ≤ e d from hd)
  have hCont : Continuous (fun ε : ℝ => ((c - ε : ℝ) : EReal)) :=
    continuous_coe_real_ereal.comp (continuous_const.sub continuous_id)
  have hLim : Tendsto (fun ε : ℝ => ((c - ε : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) (𝓝 (c : EReal)) := by
    have H : ContinuousWithinAt (fun ε : ℝ => ((c - ε : ℝ) : EReal)) (Ioi 0) 0 :=
      hCont.continuousWithinAt
    simpa only [ContinuousWithinAt, sub_zero] using H
  apply le_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact hLower ε hε

/-- The normalized positive sign weights disintegrate the observed joint law
over every measurable magnitude set. -/
theorem real_folded_sign_posterior_disintegrates {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0)
    (s : Fin d → Fin 2) {U : Set (Fin d → ℝ)} (hU : MeasurableSet U) :
    let μ := (stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))
    let q (a : Fin d → ℝ) := ENNReal.ofReal (realFoldedDensity A a s /
      (∑ t : Fin d → Fin 2, realFoldedDensity A a t))
    μ (U ×ˢ {s}) = ∫⁻ a in U, q a ∂μ.map Prod.fst := by
  classical
  intro μ q
  let F := Fin d → ℝ
  let S := Fin d → Fin 2
  let ν : Measure F := volume.restrict (realMagnitudeOrthant d)
  let p (a : F) (t : S) := realFoldedDensity A a t
  let f (z : F × S) := ENNReal.ofReal (p z.1 z.2)
  let m (a : F) := ∑ t : S, p a t
  have hp (a : F) (t : S) : 0 < p a t := realFoldedDensity_pos A hA a t
  have hm (a : F) : 0 < m a :=
    Finset.sum_pos (fun t _ => hp a t) Finset.univ_nonempty
  have hf : Measurable f := measurable_realFoldedDensity A
  have hpMeas (t : S) : Measurable (fun a : F => p a t) := by
    have h := (hf.comp (measurable_id.prodMk (measurable_const :
      Measurable (fun _ : F => t)))).ennreal_toReal
    have he : (fun a => (ENNReal.ofReal (p a t)).toReal) = fun a => p a t :=
      funext fun a => ENNReal.toReal_ofReal (hp a t).le
    exact he ▸ h
  have hmMeas : Measurable m := Finset.measurable_sum _ fun t _ => hpMeas t
  have hq : Measurable q := ((hpMeas s).div hmMeas).ennreal_ofReal
  have hprod : MeasurableSet (U ×ˢ {s}) := hU.prod (measurableSet_singleton s)
  have hleft : μ (U ×ˢ {s}) = ∫⁻ a in U, ENNReal.ofReal (p a s) ∂ν := by
    change ((stdRealGaussianVec d).map (fun x => realMagnitudeSign (A *ᵥ x))) (U ×ˢ {s}) = _
    rw [stdRealGaussianVec_map_folded_density A hA, withDensity_apply _ hprod,
      ← lintegral_indicator hprod, ← lintegral_indicator hU]
    have hmeas : AEMeasurable ((U ×ˢ {s}).indicator f) (ν.prod Measure.count) :=
      (hf.indicator hprod).aemeasurable
    rw [lintegral_prod _ hmeas]
    refine lintegral_congr fun a => ?_
    by_cases ha : a ∈ U
    · rw [Set.indicator_of_mem ha, lintegral_count, tsum_fintype]
      calc
        _ = (U ×ˢ {s}).indicator f (a,s) := by
          refine Finset.sum_eq_single s ?_ (by simp)
          intro t _ ht
          simp [ha, ht]
        _ = _ := by simp [ha, f]
    · have hi (t : S) : (U ×ˢ {s}).indicator f (a,t) = 0 := by simp [ha]
      simp only [hi, lintegral_zero, Set.indicator_of_notMem ha]
  have hMarginal : μ.map Prod.fst = ν.withDensity (fun a => ENNReal.ofReal (m a)) :=
    stdRealGaussianVec_magnitude_marginal_density A hA
  calc
    _ = ∫⁻ a in U, ENNReal.ofReal (p a s) ∂ν := hleft
    _ = ∫⁻ a, ENNReal.ofReal (m a) * (U.indicator q) a ∂ν := by
      rw [← lintegral_indicator hU]
      refine lintegral_congr fun a => ?_
      by_cases ha : a ∈ U
      · simp only [Set.indicator_of_mem ha, q]
        change ENNReal.ofReal (p a s) = ENNReal.ofReal (m a) *
          ENNReal.ofReal (p a s / m a)
        rw [← ENNReal.ofReal_mul (hm a).le, mul_div_cancel₀ _ (hm a).ne']
      · simp [ha]
    _ = ∫⁻ a, U.indicator q a ∂ν.withDensity (fun a => ENNReal.ofReal (m a)) :=
      (lintegral_withDensity_eq_lintegral_mul _ hmMeas.ennreal_ofReal (hq.indicator hU)).symm
    _ = _ := by rw [lintegral_indicator hU, hMarginal]

/-- Finite posterior weights for every observed magnitude under an invertible
design. Their Shannon entropy is the conditional sign entropy integrand. -/
theorem real_folded_sign_posterior_sums_one {d : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.det ≠ 0) (a : Fin d → ℝ) :
    let m := ∑ s : Fin d → Fin 2, realFoldedDensity A a s
    ∑ s : Fin d → Fin 2, realFoldedDensity A a s / m = 1 := by
  intro m
  have hm : 0 < m := Finset.sum_pos (fun s _ =>
    realFoldedDensity_pos A hA a s) Finset.univ_nonempty
  rw [← Finset.sum_div]
  exact div_self hm.ne'


/-- The one-bit sign label per coordinate permits exact reconstruction at an
invertible square real design. -/
theorem real_square_signal_of_folded_signs {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.det ≠ 0) (x : Fin d → ℝ) :
    let y := realMagnitudeSign (A *ᵥ x)
    A⁻¹ *ᵥ (fun i => realSignValue (y.2 i) * y.1 i) = x := by
  intro y
  have h : (fun i => realSignValue (y.2 i) * y.1 i) = A *ᵥ x :=
    funext fun i => realSignValue_mul_abs ((A *ᵥ x) i)
  rw [h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA),
    Matrix.one_mulVec]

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
