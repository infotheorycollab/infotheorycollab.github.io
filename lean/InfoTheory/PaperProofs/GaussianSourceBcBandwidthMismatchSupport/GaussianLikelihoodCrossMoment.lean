import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianDiagonalPosterior
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianEstimators

/-! The exact mixed input–output moment of a diagonal likelihood experiment. -/

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd gd_pos)

set_option maxHeartbeats 400000 in
/-- Averaging the product of an observation coordinate and its unnormalized
posterior first moment gives the corresponding Gaussian cross moment. -/
theorem gaussianDiagonalLikelihood_observation_mul_firstMoment {d : ℕ}
    (μ : Measure (Fin d → ℝ)) [IsProbabilityMeasure μ]
    (γ : Fin d → ℝ) (i : Fin d) (hU : MemLp (fun u : Fin d → ℝ => u i) 2 μ) :
    let D := diagonalGaussianDrift γ
    let F (y : Fin d → ℝ) := y i * ∫ u, u i * gd 1 (y - D u) ∂μ
    Integrable F ∧ (∫ y, F y) = sqrt (γ i) * ∫ u, u i ^ 2 ∂μ := by
  intro D F
  let E := Fin d → ℝ
  let W := awgnNoise d 1
  let J := gaussianObservationJoint μ D 1
  let K (p : E × E) := gd 1 (p.2 - D p.1)
  let readout (p : E × E) := (p.1, D p.1 + p.2)
  let f (p : E × E) := p.1 i * p.2 i
  have hD := diagonalGaussianDrift_measurable γ
  have hM : Measurable readout := measurable_fst.prodMk ((hD.comp measurable_fst).add measurable_snd)
  have hf : Measurable f := ((measurable_pi_apply i).comp measurable_fst).mul
    ((measurable_pi_apply i).comp measurable_snd)
  have hX : MemLp (fun p : E × E => p.1 i) 2 (μ.prod W) :=
    hU.comp_measurePreserving measurePreserving_fst
  have hW : MemLp (fun p : E × E => p.2 i) 2 (μ.prod W) :=
    ((memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
      (Bridge.integrable_sq_coord_awgnNoise 1 i)).comp_measurePreserving measurePreserving_snd
  have hF : Integrable (f ∘ readout) (μ.prod W) := by
    change Integrable (fun p : E × E => p.1 i * (sqrt (γ i) * p.1 i + p.2 i)) _
    exact hX.integrable_mul ((hX.const_mul _).add hW)
  have hJ : Integrable f J :=
    (integrable_map_measure hf.aestronglyMeasurable hM.aemeasurable).mpr hF
  have hDens := gaussianObservationJoint_hasDens μ hD zero_lt_one
  have hReal (p : E × E) : (ENNReal.ofReal (K p)).toReal = K p :=
    ENNReal.toReal_ofReal (gd_pos zero_lt_one _).le
  change Integrable f (gaussianObservationJoint μ D 1) at hJ
  rw [hDens.eq] at hJ
  have hp : Integrable (fun p => f p * K p) (μ.prod volume) := by
    have h := (integrable_withDensity_iff_integrable_smul' hDens.meas.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hJ
    change Integrable (fun p => (ENNReal.ofReal (K p)).toReal • f p) (μ.prod volume) at h
    simpa only [hReal, smul_eq_mul, mul_comm] using h
  have hFactor (y : E) : (∫ u, f (u, y) * K (u, y) ∂μ) = F y := by
    unfold F
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun u => by dsimp only [f, K]; ring)
  have hFp : Integrable (fun p : E × E => sqrt (γ i) * (p.1 i) ^ 2) (μ.prod W) :=
    (hX.integrable_sq).const_mul _
  have hCross : Integrable (fun p : E × E => p.1 i * p.2 i) (μ.prod W) := hX.integrable_mul hW
  refine ⟨hp.integral_prod_right.congr (ae_of_all _ hFactor), ?_⟩
  calc
    _ = ∫ y : Fin d → ℝ, ∫ u, f (u, y) * K (u, y) ∂μ :=
      integral_congr_ae (ae_of_all _ fun y => (hFactor y).symm)
    _ = ∫ p, f p * K p ∂μ.prod volume := (integral_prod_symm _ hp).symm
    _ = ∫ p, f p ∂J := by
      rw [show J = gaussianObservationJoint μ D 1 from rfl, hDens.eq,
        integral_withDensity_eq_integral_toReal_smul hDens.meas.ennreal_ofReal
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact integral_congr_ae (ae_of_all _ fun p => by
        change f p * K p = (ENNReal.ofReal (K p)).toReal • f p
        rw [hReal, smul_eq_mul, mul_comm])
    _ = ∫ p, f (readout p) ∂μ.prod W := integral_map hM.aemeasurable hf.aestronglyMeasurable
    _ = _ := by
      have hExp (p : E × E) :
          f (readout p) = sqrt (γ i) * (p.1 i) ^ 2 + p.1 i * p.2 i := by
        change p.1 i * (sqrt (γ i) * p.1 i + p.2 i) = _
        ring
      simp only [hExp]
      rw [integral_add hFp hCross, integral_const_mul]
      have hNoise : IsProbabilityMeasure W := inferInstanceAs (IsProbabilityMeasure (awgnNoise d 1))
      have hSquare : (∫ p : E × E, p.1 i ^ 2 ∂μ.prod W) = ∫ u, u i ^ 2 ∂μ := by
        simpa only [probReal_univ, one_smul] using
          (integral_fun_fst (μ := μ) (ν := W) (fun u : E => u i ^ 2))
      have hProduct : (∫ p : E × E, p.1 i * p.2 i ∂μ.prod W) = 0 := by
        rw [show (∫ p : E × E, p.1 i * p.2 i ∂μ.prod W) =
          (∫ u : E, u i ∂μ) * (∫ z : E, z i ∂W) from
            integral_prod_mul (fun u : E => u i) (fun z : E => z i),
          show (∫ z : E, z i ∂W) = 0 from awgnNoise_integral_coord 1 i, mul_zero]
      rw [hSquare, hProduct, add_zero]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
