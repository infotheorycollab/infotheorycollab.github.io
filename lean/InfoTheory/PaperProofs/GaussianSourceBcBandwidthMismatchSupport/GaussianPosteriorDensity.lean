import InfoTheory.PaperProofs.GaussianIcWeakGainSumrateSupport.DensityDivergence
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Likelihood formulas for a Gaussian observation of a measurable signal. -/

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory

namespace InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch

open InfoTheory.PaperProofs.GaussianIcWeakGainSumrate (HasDens gd gd_pos gd_le pk sqn)

/-- Joint law of the input sample and a translated Gaussian noise vector. -/
def gaussianObservationJoint {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) (drift : A → Fin n → ℝ) (N : ℝ) :
    Measure (A × (Fin n → ℝ)) :=
  (μ.prod (awgnNoise n N)).map (fun p => (p.1, drift p.1 + p.2))

/-- The Gaussian observation has its usual positive likelihood with respect
to the input law times Lebesgue measure. -/
theorem gaussianObservationJoint_hasDens {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) {N : ℝ} (hN : 0 < N) :
    HasDens (μ.prod volume) (gaussianObservationJoint μ drift N)
      (fun p => gd N (p.2 - drift p.1)) := by
  have hLaw := GaussianIcWeakGainSumrate.noise_dens (n := n) hN
  have hDensity : Measurable (fun p : A × (Fin n → ℝ) => gd N (p.2 - drift p.1)) :=
    hLaw.meas.comp (measurable_snd.sub (hDrift.comp measurable_fst))
  have hSignal : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  refine ⟨hDensity, fun p => gd_pos hN _, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfShift : Measurable (fun p : A × (Fin n → ℝ) => f (p.1, drift p.1 + p.2)) := hf.comp hSignal
  rw [gaussianObservationJoint, lintegral_map hf hSignal,
    lintegral_withDensity_eq_lintegral_mul _ hDensity.ennreal_ofReal hf,
    lintegral_prod _ hfShift.aemeasurable,
    lintegral_prod _ (hDensity.ennreal_ofReal.mul hf).aemeasurable]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (fun z : Fin n → ℝ => f (x, drift x + z)) :=
    hf.comp (measurable_const.prodMk (measurable_const.add measurable_id))
  simp only [Pi.mul_apply]
  rw [hLaw.eq, lintegral_withDensity_eq_lintegral_mul _ hLaw.meas.ennreal_ofReal hx,
    ← lintegral_add_left_eq_self _ (-(drift x))]
  refine lintegral_congr fun y => ?_
  simp [sub_eq_add_neg, add_comm]

/-- The observation density is the prior average of the Gaussian likelihood. -/
def gaussianObservationEvidence {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) (drift : A → Fin n → ℝ) (N : ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ x, gd N (y - drift x) ∂μ

theorem gaussianObservationEvidence_measurable {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (N : ℝ) : Measurable (gaussianObservationEvidence μ drift N) := by
  have hg := (GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable
  have hJoint : Measurable (fun p : (Fin n → ℝ) × A => gd N (p.1 - drift p.2)) :=
    hg.comp (measurable_fst.sub (hDrift.comp measurable_snd))
  exact hJoint.stronglyMeasurable.integral_prod_right.measurable

theorem gaussianObservationEvidence_pos {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) (y : Fin n → ℝ) :
    0 < gaussianObservationEvidence μ drift N y := by
  let ν := Measure.map drift μ
  haveI : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hDrift.aemeasurable).mpr inferInstance
  have hG : Measurable (fun z : Fin n → ℝ => gd N (y - z)) :=
    (GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable.comp
      (measurable_const.sub measurable_id)
  have hν : Integrable sqn ν :=
    (integrable_map_measure GaussianIcWeakGainSumrate.measurable_sqn.aestronglyMeasurable
      hDrift.aemeasurable).mpr hMoment
  change 0 < ∫ x, (fun z => gd N (y - z)) (drift x) ∂μ
  rw [← integral_map hDrift.aemeasurable hG.aestronglyMeasurable]
  exact GaussianIcWeakGainSumrate.dens_pos hN hν y

private theorem gaussianObservationLikelihood_integrable {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) {N : ℝ} (hN : 0 < N) (y : Fin n → ℝ) :
    Integrable (fun x => gd N (y - drift x)) μ := by
  have hG : Measurable (fun x => gd N (y - drift x)) :=
    (GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable.comp (measurable_const.sub hDrift)
  refine Integrable.of_bound hG.aestronglyMeasurable (Real.exp (pk n N)) (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (gd_pos hN _).le]
  exact gd_le hN _

/-- The observation marginal has the likelihood evidence as its positive
density with respect to Lebesgue measure. -/
theorem gaussianObservationMarginal_hasDens {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ) {N : ℝ} (hN : 0 < N) :
    HasDens volume (Measure.map Prod.snd (gaussianObservationJoint μ drift N))
      (gaussianObservationEvidence μ drift N) := by
  have hJoint := gaussianObservationJoint_hasDens μ hDrift hN
  have hEv := gaussianObservationEvidence_measurable μ hDrift N
  refine ⟨hEv, gaussianObservationEvidence_pos μ hDrift hMoment hN, ?_⟩
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hfSnd : Measurable (fun p : A × (Fin n → ℝ) => f p.2) := hf.comp measurable_snd
  rw [lintegral_map hf measurable_snd, hJoint.eq,
    lintegral_withDensity_eq_lintegral_mul _ hJoint.meas.ennreal_ofReal hfSnd,
    lintegral_withDensity_eq_lintegral_mul _ hEv.ennreal_ofReal hf,
    lintegral_prod_symm' _ (hJoint.meas.ennreal_ofReal.mul hfSnd)]
  apply lintegral_congr
  intro y
  have hSlice : Measurable (fun x => gd N (y - drift x)) :=
    (GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable.comp (measurable_const.sub hDrift)
  change (∫⁻ x, ENNReal.ofReal (gd N (y - drift x)) * f y ∂μ) =
    ENNReal.ofReal (gaussianObservationEvidence μ drift N y) * f y
  rw [lintegral_mul_const _ hSlice.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
    (gaussianObservationLikelihood_integrable μ hDrift hN y)
    (ae_of_all _ fun x => (gd_pos hN (y - drift x)).le)]
  rfl

/-- The prior density tilted by a Gaussian likelihood, normalized at a fixed
observation. -/
def gaussianObservationPosterior {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) (drift : A → Fin n → ℝ) (N : ℝ) (y : Fin n → ℝ) : Measure A :=
  μ.withDensity (fun x => ENNReal.ofReal (gd N (y - drift x) / gaussianObservationEvidence μ drift N y))

/-- The likelihood normalization gives a probability measure at every
observation. -/
theorem gaussianObservationPosterior_isProbability {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) (y : Fin n → ℝ) :
    IsProbabilityMeasure (gaussianObservationPosterior μ drift N y) := by
  let evidence := gaussianObservationEvidence μ drift N y
  have hPos := gaussianObservationEvidence_pos μ hDrift hMoment hN y
  have hInt := gaussianObservationLikelihood_integrable μ hDrift hN y
  constructor
  change (μ.withDensity (fun x => ENNReal.ofReal (gd N (y - drift x) / evidence))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hInt.div_const evidence)
      (ae_of_all _ fun x => div_nonneg (gd_pos hN _).le hPos.le), integral_div]
  change ENNReal.ofReal (evidence / evidence) = 1
  rw [div_self hPos.ne', ENNReal.ofReal_one]

/-- The posterior is equivalent to the prior at every observation whenever
the observation variance is positive. -/
theorem gaussianObservationPosterior_equivalent {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ)
    {N : ℝ} (hN : 0 < N) (y : Fin n → ℝ) :
    gaussianObservationPosterior μ drift N y ≪ μ ∧ μ ≪ gaussianObservationPosterior μ drift N y := by
  have hPos := gaussianObservationEvidence_pos μ hDrift hMoment hN y
  have hG := (GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable.comp
    (measurable_const.sub hDrift : Measurable (fun x => y - drift x))
  constructor
  · exact withDensity_absolutelyContinuous _ _
  · exact withDensity_absolutelyContinuous' (hG.div_const _).ennreal_ofReal.aemeasurable
      (ae_of_all _ fun x => (ENNReal.ofReal_pos.mpr (div_pos (gd_pos hN _) hPos)).ne')

/-- The likelihood-normalized posterior as a kernel from the observation
to the input sample. -/
def gaussianObservationPosteriorKernel {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] (drift : A → Fin n → ℝ) (N : ℝ) :
    Kernel (Fin n → ℝ) A :=
  (Kernel.const _ μ).withDensity (fun y x =>
    ENNReal.ofReal (gd N (y - drift x) / gaussianObservationEvidence μ drift N y))

private theorem gaussianObservationNormalizedLikelihood_measurable {A : Type*}
    [MeasurableSpace A] {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {drift : A → Fin n → ℝ} (hDrift : Measurable drift) (N : ℝ) :
    Measurable (fun p : (Fin n → ℝ) × A =>
      ENNReal.ofReal (gd N (p.1 - drift p.2) / gaussianObservationEvidence μ drift N p.1)) :=
  (((GaussianIcWeakGainSumrate.continuous_gd (n := n) N).measurable.comp
    (measurable_fst.sub (hDrift.comp measurable_snd))).div
    ((gaussianObservationEvidence_measurable μ hDrift N).comp measurable_fst)).ennreal_ofReal

theorem gaussianObservationPosteriorKernel_apply {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (N : ℝ) (y : Fin n → ℝ) :
    gaussianObservationPosteriorKernel μ drift N y = gaussianObservationPosterior μ drift N y := by
  unfold gaussianObservationPosteriorKernel gaussianObservationPosterior
  rw [Kernel.withDensity_apply _ (gaussianObservationNormalizedLikelihood_measurable μ hDrift N),
    Kernel.const_apply]

/-- The exact Gaussian observation experiment disintegrates into its
observation marginal followed by the normalized posterior kernel. -/
theorem gaussianObservationJoint_disintegrate {A : Type*} [MeasurableSpace A] {n : ℕ}
    (μ : Measure A) [IsProbabilityMeasure μ] {drift : A → Fin n → ℝ}
    (hDrift : Measurable drift) (hMoment : Integrable (fun x => sqn (drift x)) μ) {N : ℝ} (hN : 0 < N) :
    Measure.map Prod.swap (gaussianObservationJoint μ drift N) =
      (Measure.map Prod.snd (gaussianObservationJoint μ drift N)).compProd
        (gaussianObservationPosteriorKernel μ drift N) := by
  have hJoint := gaussianObservationJoint_hasDens μ hDrift hN
  have hMarginal := gaussianObservationMarginal_hasDens μ hDrift hMoment hN
  let e : A × (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) × A := MeasurableEquiv.prodComm
  have hSwap : MeasurePreserving e (μ.prod volume) (volume.prod μ) := Measure.measurePreserving_swap
  let density (y : Fin n → ℝ) (x : A) :=
    ENNReal.ofReal (gd N (y - drift x) / gaussianObservationEvidence μ drift N y)
  have hDensity : Measurable (Function.uncurry density) :=
    gaussianObservationNormalizedLikelihood_measurable μ hDrift N
  have hKernel (y : Fin n → ℝ) : IsProbabilityMeasure ((Kernel.const _ μ).withDensity density y) := by
    change IsProbabilityMeasure (gaussianObservationPosteriorKernel μ drift N y)
    rw [gaussianObservationPosteriorKernel_apply μ hDrift N y]
    exact gaussianObservationPosterior_isProbability μ hDrift hMoment hN y
  letI : IsMarkovKernel ((Kernel.const _ μ).withDensity density) := ⟨hKernel⟩
  let evidence := gaussianObservationEvidence μ drift N
  have hEvidence : Measurable (fun y => ENNReal.ofReal (evidence y)) :=
    (gaussianObservationEvidence_measurable μ hDrift N).ennreal_ofReal
  have hEvidenceFst : Measurable (fun p : (Fin n → ℝ) × A => ENNReal.ofReal (evidence p.1)) :=
    hEvidence.comp measurable_fst
  have hDensityPair : Measurable (fun p : (Fin n → ℝ) × A => density p.1 p.2) := hDensity
  rw [hMarginal.eq, hJoint.eq]
  change (Measure.map e ((μ.prod volume).withDensity (fun p => ENNReal.ofReal (gd N (p.2 - drift p.1))))) =
    ((volume : Measure (Fin n → ℝ)).withDensity (fun y => ENNReal.ofReal (evidence y))).compProd
      ((Kernel.const _ μ).withDensity density)
  rw [InfoTheory.Bridge.map_withDensity_of_measurePreserving e hSwap hJoint.meas.ennreal_ofReal,
    Measure.compProd_withDensity hDensity, Measure.compProd_const,
    prod_withDensity_left hEvidence, ← withDensity_mul (μ := volume.prod μ)
      hEvidenceFst hDensityPair]
  congr 1
  funext p
  have hPos := gaussianObservationEvidence_pos μ hDrift hMoment hN p.1
  change ENNReal.ofReal (gd N (p.1 - drift p.2)) =
    ENNReal.ofReal (evidence p.1) * ENNReal.ofReal (gd N (p.1 - drift p.2) / evidence p.1)
  rw [← ENNReal.ofReal_mul hPos.le]
  congr 1
  change gd N (p.1 - drift p.2) = evidence p.1 * (gd N (p.1 - drift p.2) / evidence p.1)
  rw [← mul_div_assoc, mul_div_cancel_left₀ _ hPos.ne']

/-- Conditional moments in the actual Gaussian observation experiment are
integrals against the normalized likelihood posterior. -/
theorem gaussianObservation_condExp_eq_posterior {A : Type*} [MeasurableSpace A]
    [StandardBorelSpace A] [Nonempty A] {n : ℕ} (μ : Measure A) [IsProbabilityMeasure μ]
    {drift : A → Fin n → ℝ} (hDrift : Measurable drift)
    (hMoment : Integrable (fun x => sqn (drift x)) μ) {N : ℝ} (hN : 0 < N)
    {f : A → ℝ} (hf : Measurable f) (hInt : Integrable (f ∘ Prod.fst) (gaussianObservationJoint μ drift N)) :
    let ξ := gaussianObservationJoint μ drift N
    ξ[f ∘ Prod.fst | MeasurableSpace.comap Prod.snd (inferInstanceAs (MeasurableSpace (Fin n → ℝ)))]
      =ᵐ[ξ] fun p => ∫ x, f x ∂gaussianObservationPosterior μ drift N p.2 := by
  intro ξ
  let K := gaussianObservationPosteriorKernel μ drift N
  have hShift : Measurable (fun p : A × (Fin n → ℝ) => (p.1, drift p.1 + p.2)) :=
    measurable_fst.prodMk ((hDrift.comp measurable_fst).add measurable_snd)
  haveI : IsProbabilityMeasure ξ :=
    (Measure.isProbabilityMeasure_map_iff hShift.aemeasurable).mpr inferInstance
  letI : IsMarkovKernel K := ⟨fun y => by
    change IsProbabilityMeasure (gaussianObservationPosteriorKernel μ drift N y)
    rw [gaussianObservationPosteriorKernel_apply μ hDrift N y]
    exact gaussianObservationPosterior_isProbability μ hDrift hMoment hN y⟩
  have hDist := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (μ := ξ) measurable_snd measurable_fst (κ := K)
    (gaussianObservationJoint_disintegrate μ hDrift hMoment hN)
  have hMarginal : MeasurePreserving Prod.snd ξ (Measure.map Prod.snd ξ) := ⟨measurable_snd, rfl⟩
  refine (condExp_ae_eq_integral_condDistrib measurable_snd measurable_fst.aemeasurable
    hf.stronglyMeasurable hInt).trans ?_
  filter_upwards [hMarginal.quasiMeasurePreserving.ae_eq_comp hDist] with p hp
  dsimp only [Function.comp_def] at hp
  rw [hp, gaussianObservationPosteriorKernel_apply μ hDrift N p.2]

end InfoTheory.PaperProofs.GaussianSourceBcBandwidthMismatch
