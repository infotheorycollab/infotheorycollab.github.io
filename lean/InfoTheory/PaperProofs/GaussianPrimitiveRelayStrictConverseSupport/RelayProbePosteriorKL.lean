import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalKL
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInputEntropy
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbePosterior
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeReference

/-! Conditional divergence of the probe posterior to the Gaussian regression reference. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The Gaussian kernel with observation-dependent mean and fixed variance. -/
noncomputable def gaussianProbeKernel {O : Type*} [MeasurableSpace O] {n : ℕ}
    (m : O → V n) (v : ℝ) : Kernel O (V n) :=
  (Kernel.const O volume).withDensity fun a z => ENNReal.ofReal (gd v (z - m a))

private theorem gaussianProbeKernel_apply {O : Type*} [MeasurableSpace O] {n : ℕ}
    {m : O → V n} (hm : Measurable m) (v : ℝ) (a : O) :
    gaussianProbeKernel m v a = volume.withDensity (fun z => ENNReal.ofReal (gd v (z - m a))) := by
  have hMeas : Measurable (fun p : O × V n => ENNReal.ofReal (gd v (p.2 - m p.1))) :=
    ((measurable_gd v).comp (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal
  rw [gaussianProbeKernel, Kernel.withDensity_apply _ hMeas, Kernel.const_apply]

private theorem gaussianProbeKernel_markov {O : Type*} [MeasurableSpace O] {n : ℕ}
    {m : O → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    IsMarkovKernel (gaussianProbeKernel m v) := by
  refine ⟨fun a => ⟨?_⟩⟩
  rw [gaussianProbeKernel_apply hm, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  exact lintegral_shifted_gd (m a) hv

private theorem gaussianProbeReference_eq_compProd {O : Type*} [MeasurableSpace O] {n : ℕ}
    (ν : Measure O) [IsProbabilityMeasure ν] {m : O → V n} (hm : Measurable m)
    {v : ℝ} (hv : 0 < v) :
    gaussianProbeReference ν m v = ν ⊗ₘ gaussianProbeKernel m v := by
  have hMeas : Measurable (fun p : O × V n => ENNReal.ofReal (gd v (p.2 - m p.1))) :=
    ((measurable_gd v).comp (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal
  have : IsMarkovKernel (gaussianProbeKernel m v) := gaussianProbeKernel_markov hm hv
  have : IsSFiniteKernel ((Kernel.const O volume).withDensity
      (fun a z => ENNReal.ofReal (gd v (z - m a)))) :=
    inferInstanceAs (IsSFiniteKernel (gaussianProbeKernel m v))
  rw [gaussianProbeKernel, Measure.compProd_withDensity hMeas, Measure.compProd_const]
  rfl

private theorem awgnPosterior_fibre_eq_gaussianProbeKernel_withDensity {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ)
    {p : V n → ℝ≥0∞} (hp : Measurable p) (hμ : μ = volume.withDensity p)
    {m : V n → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v) :
    let d a z := p z * awgnPosteriorRatio μ t a z / ENNReal.ofReal (gd v (z - m a))
    Measurable (Function.uncurry d) ∧
      ∀ a, awgnPosterior μ t a = (gaussianProbeKernel m v a).withDensity (d a) := by
  let d a z := p z * awgnPosteriorRatio μ t a z / ENNReal.ofReal (gd v (z - m a))
  have hMeas : Measurable (fun q : V n × V n => ENNReal.ofReal (gd v (q.2 - m q.1))) :=
    ((measurable_gd v).comp (measurable_snd.sub (hm.comp measurable_fst))).ennreal_ofReal
  have hd : Measurable (Function.uncurry d) :=
    ((hp.comp measurable_snd).mul (measurable_awgnPosteriorRatio μ t)).div hMeas
  refine ⟨hd, fun a => ?_⟩
  rw [gaussianProbeKernel_apply hm, awgnPosterior_apply]
  have hChannel : Measurable (fun z : V n => ENNReal.ofReal (gd 1 (a - Real.sqrt t • z))) :=
    ((measurable_gd 1).comp ((measurable_const (a := a)).sub
      ((measurable_const (a := Real.sqrt t)).smul measurable_id))).ennreal_ofReal
  have hRatio : Measurable (awgnPosteriorRatio μ t a) := hChannel.div measurable_const
  have hg : Measurable (fun z : V n => ENNReal.ofReal (gd v (z - m a))) :=
    ((measurable_gd v).comp (measurable_id.sub measurable_const)).ennreal_ofReal
  have hdA : Measurable (d a) := (hp.mul hRatio).div hg
  have hInputDensity : μ.withDensity (awgnPosteriorRatio μ t a) =
      volume.withDensity (p * awgnPosteriorRatio μ t a) :=
    (congrArg (fun ξ : Measure (V n) => ξ.withDensity (awgnPosteriorRatio μ t a)) hμ).trans
      (withDensity_mul _ hp hRatio).symm
  rw [hInputDensity, ← withDensity_mul _ hg hdA]
  apply congrArg (fun u : V n → ℝ≥0∞ => (volume : Measure (V n)).withDensity u)
  funext z
  let g := ENNReal.ofReal (gd v (z - m a))
  let q := awgnPosteriorRatio μ t a z
  change p z * q = g * (p z * q / g)
  rw [div_eq_mul_inv, show g * (p z * q * g⁻¹) = (g * g⁻¹) * (p z * q) by ac_rfl,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (gd_pos hv _)).ne' ENNReal.ofReal_ne_top, one_mul]

/-- The average posterior divergence to the Gaussian regression reference has the
cross-entropy formula. The input entropy and the probe mutual information appear
separately, and the Gaussian cost uses the actual squared error. -/
theorem awgnPosterior_gaussianKL_integral {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ)
    {p : V n → ℝ≥0∞} (hp : Measurable p) (hμ : μ = volume.withDensity p)
    (hSq : Integrable (nsq : V n → ℝ) μ) (hLog : Integrable (llr μ volume) μ)
    {m : V n → V n} (hm : Measurable m) {v : ℝ} (hv : 0 < v)
    (hErr : Integrable (fun q => nsq (q.2 - m q.1)) ((awgnJoint μ t).map Prod.swap)) :
    let ν := awgnMarg μ t
    let J := (awgnJoint μ t).map Prod.swap
    let R := gaussianProbeKernel m v
    (∀ᵐ a ∂ν, klDiv (awgnPosterior μ t a) (R a) ≠ ⊤) ∧
      (∫ a, (klDiv (awgnPosterior μ t a) (R a)).toReal ∂ν) =
        awgnMI μ t - entropyRelativeTo μ volume + (n : ℝ) / 2 * Real.log (2 * Real.pi * v) +
          (∫ q, nsq (q.2 - m q.1) ∂J) / (2 * v) := by
  let ν := awgnMarg μ t
  let J := (awgnJoint μ t).map Prod.swap
  let R := gaussianProbeKernel m v
  let T (q : V n × V n) := (q.1, Real.sqrt t • q.1 + q.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hK : IsProbabilityMeasure (awgnJoint μ t) :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hν : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 hK
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).2 hK
  have hR : IsMarkovKernel R := gaussianProbeKernel_markov hm hv
  have hAC : μ ≪ volume := hμ.symm ▸ withDensity_absolutelyContinuous _ _
  obtain ⟨hP, hInt, hEnt⟩ := awgn_conditionalEntropy μ hSq hAC hLog t
  obtain ⟨hFin, hKL⟩ := gaussianProbeReference_kl J ν hm hv hP hInt hErr
  have hLaw : J = ν ⊗ₘ awgnPosterior μ t := awgnJoint_swap_eq_awgnPosterior μ t
  have hRef : gaussianProbeReference ν m v = ν ⊗ₘ R := gaussianProbeReference_eq_compProd ν hm hv
  let d a z := p z * awgnPosteriorRatio μ t a z / ENNReal.ofReal (gd v (z - m a))
  obtain ⟨hd, hRatioAt⟩ := awgnPosterior_fibre_eq_gaussianProbeKernel_withDensity μ t hp hμ hm hv
  have hRatio : awgnPosterior μ t = R.withDensity d := by
    refine Kernel.ext fun a => ?_
    rw [Kernel.withDensity_apply _ hd]
    exact hRatioAt a
  have hFin' : klDiv (ν ⊗ₘ awgnPosterior μ t) (ν ⊗ₘ R) ≠ ⊤ := by
    rwa [hLaw, hRef] at hFin
  obtain ⟨hFibre, hAvg⟩ := klDiv_compProd_eq_integral_of_density ν (awgnPosterior μ t) R _ hd hRatio hFin'
  refine ⟨hFibre, ?_⟩
  rw [← hAvg, ← hLaw, ← hRef, hKL]
  change awgnMI μ t = entropyRelativeTo μ volume - entropyRelativeTo J (ν.prod volume) at hEnt
  linarith

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
