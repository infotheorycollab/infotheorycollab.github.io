import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeProjection
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalRisk

/-! A finite noisy observation cannot determine a relay cell's nonatomic input exactly. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

private theorem awgnMMSE_attained {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (nsq : V n → ℝ) μ) (t : ℝ) :
    ∃ est : V n → V n, Measurable est ∧
      Integrable (fun p => nsq (p.1 - est p.2)) (awgnJoint μ t) ∧
      awgnMMSE μ t = ∫ p, nsq (p.1 - est p.2) ∂(awgnJoint μ t) := by
  let J := awgnJoint μ t
  let T (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hFst : J.map Prod.fst = μ := by
    change (((μ.prod (gam n 1)).map T).map Prod.fst) = μ
    rw [Measure.map_map measurable_fst hT]
    change (μ.prod (gam n 1)).map Prod.fst = μ
    simp [Measure.map_fst_prod]
  have hSqJ : Integrable (fun p : V n × V n => nsq p.1) J := by
    refine (integrable_map_measure measurable_nsq.aestronglyMeasurable measurable_fst.aemeasurable).1 ?_
    rwa [hFst]
  exact (block_sqError_inf_attained_and_eq_conditionalMean
    (μ := J) (Z := Prod.fst) (obs := Prod.snd) measurable_fst hSqJ measurable_snd).1

private theorem sqError_pos_of_nonatomic_product_reference {n : ℕ}
    (J : Measure (V n × V n)) [IsProbabilityMeasure J]
    (μ ν : Measure (V n)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hAtom : ∀ z, μ {z} = 0) (hAC : J ≪ μ.prod ν)
    {est : V n → V n} (hEst : Measurable est)
    (hInt : Integrable (fun p => nsq (p.1 - est p.2)) J) :
    0 < ∫ p, nsq (p.1 - est p.2) ∂J := by
  let cost (p : V n × V n) := nsq (p.1 - est p.2)
  have hNN (p : V n × V n) : 0 ≤ cost p := nsq_nonneg _
  have hCost : Integrable cost J := hInt
  change 0 < ∫ p, cost p ∂J
  refine lt_of_le_of_ne (integral_nonneg hNN) ?_
  intro hZero
  have hCostAE : cost =ᵐ[J] 0 :=
    (integral_eq_zero_iff_of_nonneg (μ := J) (f := cost) hNN hCost).1 hZero.symm
  let G : Set (V n × V n) := {p | p.1 = est p.2}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_fst (hEst.comp measurable_snd)
  have hAlmost : ∀ᵐ p ∂J, p ∈ G := by
    filter_upwards [hCostAE] with p hp
    change nsq (p.1 - est p.2) = 0 at hp
    change p.1 = est p.2
    apply sub_eq_zero.mp
    ext i
    change (p.1 - est p.2) i = 0
    have hSqZero : ((p.1 - est p.2) i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg ((p.1 - est p.2) j))).1 hp i
        (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hSqZero
  have hRef : (μ.prod ν) G = 0 := by
    rw [Measure.prod_apply_symm hG]
    have hSet (y : V n) : (fun x => (x, y)) ⁻¹' G = {est y} := rfl
    simp_rw [hSet, hAtom, lintegral_zero]
  have hOne : J G = 1 :=
    (ae_mem_iff_measure_eq hG.nullMeasurableSet).1 hAlmost |>.trans measure_univ
  exact one_ne_zero (hOne.symm.trans (hAC hRef))

/-- When the Gaussian channel input has no atoms, the attainable minimum squared error
is strictly positive. The joint law is absolutely continuous with respect to the product
of the marginals, under which every measurable estimator graph has measure zero. -/
theorem awgnMMSE_pos_of_noAtoms {n : ℕ} (μ : Measure (V n)) [IsProbabilityMeasure μ]
    (hSq : Integrable (nsq : V n → ℝ) μ) (hAtom : ∀ z, μ {z} = 0) (t : ℝ) :
    0 < awgnMMSE μ t := by
  let J := awgnJoint μ t
  let A := awgnMarg μ t
  let T (p : V n × V n) := (p.1, Real.sqrt t • p.1 + p.2)
  have hT : Measurable T := measurable_fst.prodMk
    (((measurable_const (a := Real.sqrt t)).smul measurable_fst).add measurable_snd)
  have hJ : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hA : IsProbabilityMeasure A :=
    (Measure.isProbabilityMeasure_map_iff
      (μ := J) (measurable_snd (α := V n) (β := V n)).aemeasurable).2 hJ
  obtain ⟨est, hEst, hInt, hEq⟩ := awgnMMSE_attained μ hSq t
  have hAC : J ≪ μ.prod A := (klDiv_ne_top_iff.1 (awgnMI_ne_top μ hSq t)).1
  rw [hEq]
  exact sqError_pos_of_nonatomic_product_reference J μ A hAtom hAC hEst hInt

namespace RelayCode

/-- Positive-dimensional relay cells have strictly positive conditional probe risk, even
under the normalized version selected for null cells. -/
theorem relaySlice_awgnMMSE_pos {n M K : ℕ} (c : RelayCode n M K) (hn : 0 < n)
    (S t : ℝ) (f : Fin M × Fin K) :
    0 < awgnMMSE (c.relaySliceKernel S f) t := by
  refine awgnMMSE_pos_of_noAtoms _ (c.relaySlice_sq_integrable S f) ?_ t
  intro z
  change (volume.withDensity (fun x => ENNReal.ofReal (c.relaySliceDensity S f.1 f.2 x))) {z} = 0
  apply withDensity_absolutelyContinuous
  rw [← Set.univ_pi_singleton, volume_pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, hn⟩ : Fin n)) (measure_singleton _)

/-- The normalized conditional-mean error in the manuscript is strictly positive under
each finite prior of distinct codewords. -/
theorem relayProbe_conditionalMeanError_pos {n M K : ℕ} (c : RelayCode n M K) [NeZero M] [NeZero K]
    (hn : 0 < n) (hinj : Function.Injective c.x) (S t : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    0 < (1 / (n : ℝ)) *
      ∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | MeasurableSpace.comap obs inferInstance]) p)) ∂μ := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let obs (p : Fin M × V n × V n) := ((c.x p.1, c.J S p), c.relayProbe S t p)
  let u (f : Fin M × Fin K) := awgnMMSE (c.relaySliceKernel S f) t
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hObs : Measurable obs := by
    have hProbe : Measurable (c.relayProbe S t) :=
      ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
        (measurable_snd.comp measurable_snd)
    exact (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hRisk := (block_sqError_inf_eq_conditionalMean (c.measurable_Z S)
    (c.relay_output_sq_integrable_prior S π) hObs).symm.trans
      (c.relayProbe_risk_eq_fibreAverage hinj S t π)
  change 0 < (1 / (n : ℝ)) * _
  rw [hRisk]
  have hPos (f : Fin M × Fin K) : 0 < u f := c.relaySlice_awgnMMSE_pos hn S t f
  have hSupport : Function.support u = Set.univ :=
    Set.eq_univ_of_forall fun f => (hPos f).ne'
  have hAvg : 0 < ∫ f, u f ∂ρ :=
    (integral_pos_iff_support_of_nonneg (fun f => (hPos f).le) Integrable.of_finite).2
      (by simp [hSupport])
  exact mul_pos (one_div_pos.mpr (Nat.cast_pos.mpr hn)) hAvg

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
