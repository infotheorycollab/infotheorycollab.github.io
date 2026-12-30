import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.ScalarGaussianReadouts

/-! The covariance of the posterior error under a Gaussian readout. -/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped Matrix ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

theorem gaussianReadouts_measurable {i k : Type*} [Fintype i] [Fintype k]
    (rows : Matrix i k ℝ) : Measurable (gaussianReadouts rows) := by
  apply Measurable.of_eval
  intro r
  simp_rw [gaussianReadouts_eval]
  exact Finset.measurable_sum _ fun l _ => measurable_const.mul
    ((measurable_pi_apply l).comp (WithLp.measurable_ofLp 2 (k → ℝ)))

set_option maxHeartbeats 800000 in
/-- An orthogonal residual is independent of the observations, so the linear
predictor is the conditional mean and the residual Gram matrix is the conditional
covariance. -/
theorem gaussian_posterior_covariance {i j k : Type*} [Fintype i] [Fintype j] [Fintype k]
    (source : Matrix i k ℝ) (obs : Matrix j k ℝ) (gain : Matrix i j ℝ)
    (hOrthogonal : (source - gain * obs) * obsᵀ = 0) (a b : i) :
    let μ := stdGaussian (EuclideanSpace ℝ k)
    let m := MeasurableSpace.comap (gaussianReadouts obs) inferInstance
    let X := gaussianReadouts source
    let residual (r : i) := fun z => X z r - μ[fun z => X z r | m] z
    μ[residual a * residual b | m] =ᵐ[μ]
      fun _ => ((source - gain * obs) * (source - gain * obs)ᵀ) a b := by
  intro μ m X residual
  let rows := source - gain * obs
  let R := gaussianReadouts rows
  let O := gaussianReadouts obs
  have hIndep : IndepFun R O μ := gaussianReadouts_independent rows obs hOrthogonal
  let m₀ := WithLp.measurableSpace 2 (k → ℝ)
  let mR := MeasurableSpace.comap R inferInstance
  have hR : @Measurable (EuclideanSpace ℝ k) (i → ℝ) m₀ inferInstance R :=
    gaussianReadouts_measurable rows
  have hO : @Measurable (EuclideanSpace ℝ k) (j → ℝ) m₀ inferInstance O :=
    gaussianReadouts_measurable obs
  have hRle : mR ≤ m₀ := hR.comap_le
  have hOle : m ≤ m₀ := hO.comap_le
  have hRObs : @Measurable (EuclideanSpace ℝ k) (i → ℝ) mR inferInstance R :=
    Measurable.of_comap_le le_rfl
  have hRCoord (r : i) : StronglyMeasurable[mR] (fun z => R z r) :=
    ((measurable_pi_apply r).comp hRObs).stronglyMeasurable
  have hRMean (r : i) : μ[fun z => R z r | m] =ᵐ[μ] fun _ => 0 := by
    have hZero : (∫ z, R z r ∂μ) = 0 := gaussianReadouts_mean rows r
    simpa only [hZero] using
      (condExp_indep_eq (μ := μ) (m₁ := mR) (m₂ := m) hRle hOle (hRCoord r) hIndep)
  have hPrediction (r : i) :
      (fun z => gaussianReadouts (gain * obs) z r) =
        (fun z => ∑ l, gain r l * O z l) := by
    funext z
    simp only [O, gaussianReadouts_eq_mulVec]
    change ((gain * obs) *ᵥ z.ofLp) r = (gain *ᵥ (obs *ᵥ z.ofLp)) r
    rw [mulVec_mulVec]
  have hCenter (r : i) : residual r =ᵐ[μ] fun z => R z r := by
    let G := fun z => gaussianReadouts (gain * obs) z r
    have hXSplit : (fun z => X z r) = (fun z => R z r) + G := by
      funext z
      simp only [X, R, G, rows, gaussianReadouts_eq_mulVec, sub_mulVec, Pi.add_apply,
        Pi.sub_apply, sub_add_cancel]
    have hGObs : StronglyMeasurable[m] G := by
      have hOMeas : @Measurable (EuclideanSpace ℝ k) (j → ℝ) m inferInstance O :=
        Measurable.of_comap_le le_rfl
      rw [show G = (fun z => ∑ l, gain r l * O z l) from hPrediction r]
      exact (Finset.measurable_sum _ fun l _ =>
        measurable_const.mul ((measurable_pi_apply l).comp hOMeas)).stronglyMeasurable
    have hGInt : Integrable G μ := ((gaussianReadouts_gaussian (gain * obs)).eval r).integrable
    have hRInt : Integrable (fun z => R z r) μ :=
      ((gaussianReadouts_gaussian rows).eval r).integrable
    have hMean : μ[fun z => X z r | m] =ᵐ[μ] G := by
      rw [hXSplit]
      filter_upwards [condExp_add hRInt hGInt m, hRMean r] with z hz hZero
      rw [hz, Pi.add_apply, hZero, zero_add,
        condExp_of_stronglyMeasurable (μ := μ) hOle hGObs hGInt]
    filter_upwards [hMean] with z hz
    change X z r - μ[fun v => X v r | m] z = R z r
    rw [hz, congrFun hXSplit z, Pi.add_apply, add_sub_cancel_right]
  have hCond : μ[(fun z => R z a * R z b) | m] =ᵐ[μ]
      fun _ => (rows * rowsᵀ) a b := by
    have hStrong : StronglyMeasurable[mR] (fun z => R z a * R z b) :=
      (hRCoord a).mul (hRCoord b)
    have hMoment : (∫ z, R z a * R z b ∂μ) = (rows * rowsᵀ) a b :=
      gaussianReadouts_crossMoment rows rows a b
    simpa only [hMoment] using
      (condExp_indep_eq (μ := μ) (m₁ := mR) (m₂ := m) hRle hOle hStrong hIndep)
  have hPair : residual a * residual b =ᵐ[μ] fun z => R z a * R z b :=
    (hCenter a).mul (hCenter b)
  exact (condExp_congr_ae (m := m) hPair).trans hCond

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
