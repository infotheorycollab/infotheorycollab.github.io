import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodCovariance
import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianPosteriorContinuity

/-! The scalar posterior risk as a likelihood integral. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (gd continuous_gd sqn)

/-- The expected conditional variance is the prior second moment minus
the integrated square of the posterior mean. The latter is written directly
in the likelihood coordinates with the observation density included. -/
theorem gaussianObservation_expectedVariance_eq_weightedMoments {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) {f : A → ℝ} (hf : Measurable f) (hLp : MemLp f 2 μ) :
    let J := gaussianObservationJoint μ drift N
    let H := MeasurableSpace.comap (Prod.snd : A × (Fin n → ℝ) → _) inferInstance
    letI : MeasurableSpace (A × (Fin n → ℝ)) := Prod.instMeasurableSpace
    (∫ p, (J[(fun p => (f p.1) ^ 2) | H] p - (J[f ∘ Prod.fst | H] p) ^ 2) ∂J) =
      (∫ x, f x ^ 2 ∂μ) -
      (∫ y, (∫ x, f x * gd N (y - drift x) ∂μ) ^ 2 / gaussianObservationEvidence μ drift N y) := by
  intro J H
  letI : MeasurableSpace (A × (Fin n → ℝ)) := Prod.instMeasurableSpace
  let j := J.map Prod.snd
  let p := gaussianObservationEvidence μ drift N
  let m (y : Fin n → ℝ) := ∫ x, f x * gd N (y - drift x) ∂μ
  let M := J[f ∘ Prod.fst | H]
  have hShift : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  have hH : H ≤ inferInstanceAs (MeasurableSpace (A × (Fin n → ℝ))) := measurable_snd.comap_le
  have hF := gaussianObservationJoint_fst_preserving μ hDrift N
  have hJoinLP := hLp.comp_measurePreserving hF
  have hM2 : Integrable (fun x => (M x) ^ 2) J :=
    (hJoinLP.condExp (m := H) (by norm_num)).integrable_sq
  have hRaw : (∫ x : A × (Fin n → ℝ), J[(fun x => f x.1 ^ 2) | H] x ∂J) =
      ∫ x, f x ^ 2 ∂μ := by
    rw [integral_condExp hH]
    rw [← hF.map_eq, integral_map hF.aemeasurable (hf.pow_const 2).aestronglyMeasurable]
  have hRatio : M =ᵐ[J] fun x => m x.2 / p x.2 := by
    have hCE := gaussianObservation_condExp_eq_posterior μ hDrift hMoment hN hf
      (hF.integrable_comp_of_integrable (hLp.integrable (by norm_num)))
    filter_upwards [hCE] with x hx
    exact hx.trans (gaussianObservationPosterior_integral_eq_ratio μ hDrift hMoment hN f x.2)
  have hL : Measurable (fun z : (Fin n → ℝ) × A => gd N (z.1 - drift z.2)) :=
    (continuous_gd (n := n) N).measurable.comp (measurable_fst.sub (hDrift.comp measurable_snd))
  have hNum : Measurable m :=
    ((hf.comp measurable_snd).mul hL).stronglyMeasurable.integral_prod_right'.measurable
  have hDen : Measurable p := gaussianObservationEvidence_measurable μ hDrift N
  have hMR : Measurable (fun y => (m y / p y) ^ 2) := (hNum.div hDen).pow_const 2
  have hObs := gaussianObservationMarginal_hasDens μ hDrift hMoment hN
  have hSquare : (∫ x, (M x) ^ 2 ∂J) =
      ∫ y, (m y) ^ 2 / p y := by
    have hPull : (∫ x : A × (Fin n → ℝ), (m x.2 / p x.2) ^ 2 ∂J) =
        ∫ y, (m y / p y) ^ 2 ∂j :=
      (integral_map measurable_snd.aemeasurable hMR.aestronglyMeasurable).symm
    rw [integral_congr_ae (hRatio.mono fun x hx => congrArg (· ^ (2 : ℕ)) hx), hPull]
    change (∫ y, (m y / p y) ^ 2 ∂J.map Prod.snd) = ∫ y, (m y) ^ 2 / p y
    rw [hObs.eq, integral_withDensity_eq_integral_toReal_smul hDen.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    have hp : 0 < p y := gaussianObservationEvidence_pos μ hDrift hMoment hN y
    change (ENNReal.ofReal (p y)).toReal • (m y / p y) ^ 2 = (m y) ^ 2 / p y
    rw [ENNReal.toReal_ofReal hp.le, smul_eq_mul]
    field_simp [hp.ne']
  change (∫ x, (J[(fun x => f x.1 ^ 2) | H] x - (M x) ^ 2) ∂J) =
    (∫ x, f x ^ 2 ∂μ) - (∫ y, (m y) ^ 2 / p y)
  rw [integral_sub integrable_condExp hM2, hRaw, hSquare]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
