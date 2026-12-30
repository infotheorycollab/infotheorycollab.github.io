import InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatchSupport.GaussianLikelihoodCovariance

/-! Information of a Gaussian observation of a measurable input. -/

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped MeasureTheory ENNReal

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate
  (HasDens gd dens sqn out h0 H kl_dens noise_entropy noise_sqn gd_nice dens_nice
    out_sqn out_dens push_integrable push_integral)

/-- The Gaussian observation marginal is the Gaussian smoothing of the
drift's pushforward law. -/
theorem gaussianObservationJoint_snd_eq_out {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (N : ℝ) :
    (gaussianObservationJoint μ drift N).map Prod.snd = out (μ.map drift) N := by
  have hMap : MeasurePreserving drift μ (μ.map drift) := ⟨hDrift, rfl⟩
  have hProd := hMap.prod (MeasurePreserving.id (awgnNoise n N))
  have hShift : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  rw [gaussianObservationJoint, Measure.map_map measurable_snd hShift]
  unfold out Measure.conv
  rw [← hProd.map_eq, Measure.map_map (by fun_prop) hProd.measurable]
  rfl

/-- The residual obtained by subtracting the drift has the original noise law. -/
theorem gaussianObservationJoint_noise_preserving {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (N : ℝ) :
    MeasurePreserving (fun p : A × (Fin n → ℝ) => p.2 - drift p.1)
      (gaussianObservationJoint μ drift N) (awgnNoise n N) := by
  let f (p : A × (Fin n → ℝ)) := p.2 - drift p.1
  let W := awgnNoise n N
  let g (p : A × (Fin n → ℝ)) := (p.1, drift p.1 + p.2)
  have hf : Measurable f := measurable_snd.sub (hDrift.comp measurable_fst)
  have hg : Measurable g := measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  have hEq : f ∘ g = Prod.snd := by funext p; simp [f, g]
  refine ⟨hf, ?_⟩
  change ((μ.prod W).map g).map f = W
  rw [Measure.map_map hf hg, hEq]
  exact (measurePreserving_snd (μ := μ) (ν := W)).map_eq

/-- Mutual information between a latent input and its Gaussian observation
is the output entropy minus the Gaussian noise entropy. -/
theorem gaussianObservation_jointInformation_eq_entropyDiff {A : Type*} [MeasurableSpace A]
    {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) :
    let J := gaussianObservationJoint μ drift N
    let ν := μ.map drift
    klDiv J (μ.prod (J.map Prod.snd)) ≠ ∞ ∧
      (klDiv J (μ.prod (J.map Prod.snd))).toReal = H ν N - h0 n N := by
  intro J ν
  let P := out ν N
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hDrift.aemeasurable).mpr inferInstance
  have hShift : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  have hν : Integrable sqn ν :=
    (integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
      hDrift.aemeasurable).mpr hMoment
  have hJ := gaussianObservationJoint_hasDens μ hDrift hN
  have hP : HasDens volume P (dens ν N) := out_dens hN hν
  have hProd : HasDens (μ.prod volume) (μ.prod P) (fun p => dens ν N p.2) :=
    ⟨hP.meas.comp measurable_snd, fun p => hP.pos p.2, by
      rw [hP.eq, prod_withDensity_right hP.meas.ennreal_ofReal]⟩
  have hNoise := gaussianObservationJoint_noise_preserving μ hDrift N
  have hOut : MeasurePreserving Prod.snd J P :=
    ⟨measurable_snd, gaussianObservationJoint_snd_eq_out μ hDrift N⟩
  have hNoiseLog : Integrable (fun z : Fin n → ℝ => Real.log (gd N z)) (awgnNoise n N) :=
    (gd_nice (n := n) hN).integrable (noise_sqn N)
  have hOutLog := (dens_nice hN hν).integrable (out_sqn hν N)
  rw [hOut.map_eq]
  have h := kl_dens hJ hProd (hNoise.integrable_comp_of_integrable hNoiseLog)
    (hOut.integrable_comp_of_integrable hOutLog)
  refine ⟨h.1, h.2.trans ?_⟩
  rw [push_integral hNoise.measurable hNoise.map_eq (gd_nice hN).meas.log,
    push_integral measurable_snd hOut.map_eq hP.meas.log, noise_entropy hN, H]
  ring

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
