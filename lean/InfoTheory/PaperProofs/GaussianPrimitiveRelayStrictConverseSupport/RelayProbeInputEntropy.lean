import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformation
import InfoTheory.PaperProofs.RdpFisherWassersteinLawSupport.InformationTransport

/-! The Gaussian probe reduces the differential entropy by its mutual information. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (entropyRelativeTo llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The conditional input entropy after the Gaussian probe has the exact entropy loss
given by the probe mutual information. Its conditional log density is integrable. -/
theorem awgn_conditionalEntropy {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (nsq : V n → ℝ) μ) (hAC : μ ≪ volume)
    (hLog : Integrable (llr μ volume) μ) (t : ℝ) :
    let J := (awgnJoint μ t).map Prod.swap
    let ν := awgnMarg μ t
    J ≪ ν.prod volume ∧ Integrable (llr J (ν.prod volume)) J ∧
      awgnMI μ t = entropyRelativeTo μ volume - entropyRelativeTo J (ν.prod volume) := by
  let K := awgnJoint μ t
  let J := K.map Prod.swap
  let ν := awgnMarg μ t
  let T (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hK : IsProbabilityMeasure K :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff (μ := K) measurable_swap.aemeasurable).2 hK
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (μ := K) measurable_snd.aemeasurable).2 hK
  have hMarg : J.map Prod.snd = μ := by
    rw [show J = K.map Prod.swap from rfl, Measure.map_map measurable_snd measurable_swap]
    change K.map Prod.fst = μ
    rw [show K = (μ.prod (gam n 1)).map T from rfl, Measure.map_map measurable_fst hT]
    change (μ.prod (gam n 1)).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hSwap : klDiv J (ν.prod μ) = klDiv K (μ.prod ν) := by
    apply le_antisymm
    · simpa only [J, Measure.prod_swap] using klDiv_map_le K (μ.prod ν) measurable_swap
    · have h := klDiv_map_le J (ν.prod μ) measurable_swap
      rw [Measure.prod_swap, show J = K.map Prod.swap from rfl, Measure.map_map measurable_swap measurable_swap,
        show (Prod.swap ∘ Prod.swap : V n × V n → V n × V n) = id from rfl, Measure.map_id] at h
      exact h
  have hFin : klDiv J (ν.prod μ) ≠ ⊤ := hSwap.symm ▸ awgnMI_ne_top μ hSq t
  obtain ⟨hj, hi, h⟩ :=
    InfoTheory.PaperProofs.RdpFisherWassersteinLaw.mutualInformation_eq_sub_conditional_entropy
      J ν μ hMarg hAC hLog hFin
  rw [hSwap] at h
  exact ⟨hj, hi, h⟩

namespace RelayCode

/-- The relay cell's input log density is integrable. The statement also covers the
untruncated Gaussian used as the conditional law on a null cell. -/
theorem relaySlice_llr_volume_integrable {n M K : ℕ} (c : RelayCode n M K) (S : ℝ)
    (f : Fin M × Fin K) :
    Integrable (llr (c.relaySliceKernel S f) volume) (c.relaySliceKernel S f) := by
  let ν := c.relaySliceKernel S f
  let q := c.relayIndexMass S f.2 f.1
  let a := Real.sqrt S • c.x f.1
  let d (z : V n) := ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 z)
  have hν : ν = volume.withDensity d := rfl
  have hd : Measurable d := (c.measurable_relaySliceDensity S f.1 f.2).ennreal_ofReal
  have hAC : ν ≪ volume := hν.symm ▸ withDensity_absolutelyContinuous _ _
  have hRN : ν.rnDeriv volume =ᵐ[volume] d := by
    rw [hν]
    exact Measure.rnDeriv_withDensity volume hd
  have hPos : ∀ᵐ z ∂ν, 0 < d z := by
    filter_upwards [hAC hRN, Measure.rnDeriv_pos hAC] with z hz h
    rwa [← hz]
  have hLR : llr ν volume =ᵐ[ν] fun z => Real.log (d z).toReal := by
    apply hAC
    rw [hν]
    exact llr_withDensity volume hd
  have hSq := c.relaySlice_sq_integrable S f
  have hShift : Integrable (fun z => nsq (z - a)) ν := by
    refine ((hSq.add (integrable_const (nsq a))).const_mul 2).mono'
      (measurable_nsq.comp (measurable_id.sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (nsq_nonneg _)]
    change nsq (z - a) ≤ 2 * (nsq z + nsq a)
    have h := nsq_nonneg (z + a)
    rw [nsq_add] at h
    rw [nsq_sub]
    linarith
  have hLog : Integrable (fun z : V n => Real.log (gd 1 (z - a))) ν := by
    simp_rw [log_gd_one]
    exact (integrable_const _).sub (hShift.div_const _)
  have hDensityLog : (fun z => Real.log (d z).toReal) =ᵐ[ν]
      fun z => Real.log (gd 1 (z - a)) - Real.log q := by
    filter_upwards [hPos] with z hz
    by_cases hq : q = 0
    · simp [d, q, a, relaySliceDensity, hq, ENNReal.toReal_ofReal (gd_pos zero_lt_one _).le]
    · have hqP : 0 < q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq)
      have hcell : c.f z = f.2 := by
        by_contra h
        simp [d, q, relaySliceDensity, hq, h] at hz
      have hVal : d z = ENNReal.ofReal (gd 1 (z - a) / q) := by
        simp [d, q, a, relaySliceDensity, hq, hcell]
      rw [hVal, ENNReal.toReal_ofReal (div_nonneg (gd_pos zero_lt_one _).le hqP.le),
        Real.log_div (gd_pos zero_lt_one _).ne' hq]
  exact (hLog.sub (integrable_const _)).congr (hLR.trans hDensityLog).symm

/-- The complete conditional entropy loss for a single Gaussian relay cell. -/
theorem relaySlice_entropyAfterProbe {n M K : ℕ} (c : RelayCode n M K) (S t : ℝ)
    (f : Fin M × Fin K) :
    let μ := c.relaySliceKernel S f
    let J := (awgnJoint μ t).map Prod.swap
    let ν := awgnMarg μ t
    J ≪ ν.prod volume ∧ Integrable (llr J (ν.prod volume)) J ∧
      awgnMI μ t = entropyRelativeTo μ volume - entropyRelativeTo J (ν.prod volume) := by
  exact awgn_conditionalEntropy (c.relaySliceKernel S f)
    (c.relaySlice_sq_integrable S f) (withDensity_absolutelyContinuous _ _)
    (c.relaySlice_llr_volume_integrable S f) t

end RelayCode

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
