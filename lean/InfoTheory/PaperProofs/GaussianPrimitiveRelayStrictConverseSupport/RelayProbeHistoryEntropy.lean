import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySufficiency
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInputEntropy

/-! The conditional entropy and finite log density needed for the final history coupling. -/

open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw (llr_withDensity)
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- The posterior density relative to Lebesgue measure is the product of the input
density and the posterior likelihood ratio. -/
theorem awgnPosterior_eq_volumeWithDensity {n : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) {p : V n → ℝ≥0∞}
    (hp : Measurable p) (hμ : μ = volume.withDensity p) (a : V n) :
    awgnPosterior μ t a = volume.withDensity (p * awgnPosteriorRatio μ t a) := by
  rw [awgnPosterior_apply]
  exact (congrArg (fun ξ : Measure (V n) => ξ.withDensity (awgnPosteriorRatio μ t a)) hμ).trans
    (withDensity_mul _ hp ((measurable_awgnPosteriorRatio μ t).comp measurable_prodMk_left)).symm

/-- The posterior after the finite history has a jointly measurable finite
real density in the normalized statistic. -/
theorem relayProbeHistory_posteriorDensity {n j : ℕ}
    (μ : Measure (V n)) [IsProbabilityMeasure μ] (t : ℝ) {p : V n → ℝ≥0∞}
    (hp : Measurable p) (hpFin : ∀ z, p z ≠ ⊤) (hμ : μ = volume.withDensity p) :
    let d (a : Fin j → V n) z :=
      (p z * awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z).toReal
    Measurable (Function.uncurry d) ∧ (∀ a z, 0 ≤ d a z) ∧
      ∀ a, relayProbeHistoryPosterior μ t a = volume.withDensity (fun z => ENNReal.ofReal (d a z)) := by
  let d (a : Fin j → V n) z :=
    (p z * awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z).toReal
  have hDP : Measurable (Function.uncurry d) :=
    ((hp.comp measurable_snd).mul (measurable_relayProbeHistoryPosteriorRatio μ t)).ennreal_toReal
  refine ⟨hDP, fun _ _ => ENNReal.toReal_nonneg, fun a => ?_⟩
  rw [relayProbeHistoryPosterior, Kernel.comap_apply, awgnPosterior_eq_volumeWithDensity μ t hp hμ]
  congr 1
  funext z
  have hR : awgnPosteriorRatio μ t (relayProbeHistoryStatistic a) z ≠ ⊤ := by
    unfold awgnPosteriorRatio
    exact ENNReal.div_ne_top ENNReal.ofReal_ne_top (awgnMargDensity_pos μ t _).ne'
  exact (ENNReal.ofReal_toReal (ENNReal.mul_ne_top (hpFin z) hR)).symm

/-- The log density for the history posterior is integrable and its mean equals that
for the scalar probe posterior whenever the input has a finite second moment and
integrable log density. -/
theorem relayProbeHistory_posteriorLog_eq {n j : ℕ} (hj : 0 < j)
    (μ : Measure (V n)) [IsProbabilityMeasure μ] {t u : ℝ}
    (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    {p : V n → ℝ≥0∞} (hp : Measurable p) (hμ : μ = volume.withDensity p)
    (hSq : Integrable (nsq : V n → ℝ) μ) (hLog : Integrable (llr μ volume) μ) :
    let J := (relayProbeHistoryJoint j μ u).map Prod.swap
    let P := (awgnJoint μ t).map Prod.swap
    let f (q : (Fin j → V n) × V n) :=
      Real.log (p q.2 * awgnPosteriorRatio μ t (relayProbeHistoryStatistic q.1) q.2).toReal
    Integrable f J ∧ (∫ q, f q ∂J) = ∫ q, llr P ((awgnMarg μ t).prod volume) q ∂P := by
  let J := (relayProbeHistoryJoint j μ u).map Prod.swap
  let P := (awgnJoint μ t).map Prod.swap
  let Q := (awgnMarg μ t).prod (volume : Measure (V n))
  let d (a z : V n) := p z * awgnPosteriorRatio μ t a z
  let h (q : V n × V n) := Real.log (d q.1 q.2).toReal
  let T (q : (Fin j → V n) × V n) := (relayProbeHistoryStatistic q.1, q.2)
  have hd : Measurable (Function.uncurry d) :=
    (hp.comp measurable_snd).mul (measurable_awgnPosteriorRatio μ t)
  have hh : Measurable h := hd.ennreal_toReal.log
  have hT : Measurable T :=
    (measurable_relayProbeHistoryStatistic.comp measurable_fst).prodMk measurable_snd
  have hY : Measurable (fun q : V n × (Fin j → V n) => (q.1, relayProbeHistoryStatistic q.2)) :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  have hMap : J.map T = P := by
    change ((relayProbeHistoryJoint j μ u).map Prod.swap).map T = (awgnJoint μ t).map Prod.swap
    rw [← relayProbeHistoryJoint_map_statistic hj μ hu, Measure.map_map hT measurable_swap,
      Measure.map_map measurable_swap hY]
    rfl
  have hK : awgnPosterior μ t = (Kernel.const (V n) volume).withDensity d := by
    ext a s hs
    rw [Kernel.withDensity_apply _ hd, Kernel.const_apply, awgnPosterior_eq_volumeWithDensity μ t hp hμ]
    rfl
  haveI : IsProbabilityMeasure (awgnJoint μ t) :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add
        measurable_snd)).aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure (awgnMarg μ t) :=
    (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 inferInstance
  haveI : IsSFiniteKernel ((Kernel.const (V n) volume).withDensity d) := by
    rw [← hK]
    infer_instance
  have hP : P = Q.withDensity (Function.uncurry d) := by
    change (awgnJoint μ t).map Prod.swap = _
    rw [awgnJoint_swap_eq_awgnPosterior, hK, Measure.compProd_withDensity hd, Measure.compProd_const]
    rfl
  obtain ⟨hAC, hInt, _⟩ := awgn_conditionalEntropy μ hSq
    (hμ.symm ▸ withDensity_absolutelyContinuous _ _) hLog t
  have hAE : llr P Q =ᵐ[P] h := by
    apply hAC
    rw [hP]
    exact llr_withDensity Q hd
  have hFinite : Integrable h P := hInt.congr hAE
  change Integrable (fun p => h (T p)) J ∧
    (∫ q, h (T q) ∂J) = ∫ q, llr P Q q ∂P
  constructor
  · change Integrable (h ∘ T) J
    rw [← integrable_map_measure hh.aestronglyMeasurable hT.aemeasurable, hMap]
    exact hFinite
  · rw [← integral_map hT.aemeasurable hh.aestronglyMeasurable, hMap, integral_congr_ae hAE]

end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
