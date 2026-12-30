import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeConditionalRisk
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeEstimate
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.TransportIMMSE

/-! The conditional I-MMSE identity for the operational relay probe. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- I-MMSE on a finite state with probability weights and finite conditional second moments. -/
theorem finiteConditionalIMMSE (hIM : VectorIMMSE) {F : Type*} [MeasurableSpace F]
    [MeasurableSingletonClass F] [Fintype F] {n : ℕ} (ρ : Measure F) [IsProbabilityMeasure ρ]
    (μ : F → Measure (V n)) (hP : ∀ f, IsProbabilityMeasure (μ f))
    (hSq : ∀ f, Integrable (nsq : V n → ℝ) (μ f)) :
    let m := fun t => (1 / (n : ℝ)) * ∫ f, awgnMMSE (μ f) t ∂ρ
    let L := fun t => (2 / (n : ℝ)) * ∫ f, awgnMI (μ f) t ∂ρ
    AntitoneOn m (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s := by
  let m := fun t => (1 / (n : ℝ)) * ∫ f, awgnMMSE (μ f) t ∂ρ
  let L := fun t => (2 / (n : ℝ)) * ∫ f, awgnMI (μ f) t ∂ρ
  have hCell (f : F) := hIM n (μ f) (hP f) (hSq f)
  change AntitoneOn m (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact integral_mono Integrable.of_finite Integrable.of_finite fun f => (hCell f).2 ha hb hab
  · intro t ht
    unfold L m
    simp only [integral_fintype (μ := ρ) Integrable.of_finite, smul_eq_mul]
    have hInt (f : F) : IntervalIntegrable (fun s => ρ.real {f} * awgnMMSE (μ f) s) volume 0 t := by
      have hSub : Set.uIcc (0 : ℝ) t ⊆ Set.Ici 0 := by
        rw [Set.uIcc_of_le ht]
        exact fun _ hs => hs.1
      have hAnti := (hCell f).2.mono hSub
      exact hAnti.intervalIntegrable.const_mul _
    rw [intervalIntegral.integral_const_mul, intervalIntegral_finset_sum' Finset.univ fun f _ => hInt f]
    simp_rw [intervalIntegral.integral_const_mul, fun f => (hCell f).1 t ht]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun f _ => by ring

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- On an operational code with distinct codewords, the normalized probe information is the integral of the
normalized conditional-mean squared error given the codeword, relay index, and probe. -/
theorem relayProbe_conditionalIMMSE [NeZero M] [NeZero K] (hIM : VectorIMMSE)
    (hinj : Function.Injective c.x) (S : ℝ) (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let obs t := fun p : Fin M × V n × V n => ((c.x p.1, c.J S p), c.relayProbe S t p)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let m t := (1 / (n : ℝ)) *
      ∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | MeasurableSpace.comap (obs t) inferInstance]) p)) ∂μ
    let L t := (2 / (n : ℝ)) * ∫ f, awgnMI (c.relaySliceKernel S f) t ∂ρ
    AntitoneOn m (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let obs t := fun p : Fin M × V n × V n => ((c.x p.1, c.J S p), c.relayProbe S t p)
  let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
  let m t := (1 / (n : ℝ)) *
    ∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | MeasurableSpace.comap (obs t) inferInstance]) p)) ∂μ
  let L t := (2 / (n : ℝ)) * ∫ f, awgnMI (c.relaySliceKernel S f) t ∂ρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff
    (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  have hObs (t : ℝ) : Measurable (obs t) := by
    have hProbe : Measurable (c.relayProbe S t) :=
      ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
        (measurable_snd.comp measurable_snd)
    exact (((measurable_of_finite c.x).comp measurable_fst).prodMk (c.measurable_J S)).prodMk hProbe
  have hRisk (t : ℝ) :
      m t = (1 / (n : ℝ)) * ∫ f, awgnMMSE (c.relaySliceKernel S f) t ∂ρ := by
    have hBridge := block_sqError_inf_eq_conditionalMean (c.measurable_Z S)
      (c.relay_output_sq_integrable_prior S π) (hObs t)
    exact congrArg ((1 / (n : ℝ)) * ·)
      (hBridge.symm.trans (c.relayProbe_risk_eq_fibreAverage hinj S t π))
  change AntitoneOn m (Set.Ici 0) ∧ ∀ t : ℝ, 0 ≤ t → L t = ∫ s in (0 : ℝ)..t, m s
  rw [show m = _ from funext hRisk]
  exact finiteConditionalIMMSE hIM ρ (c.relaySliceKernel S) (fun _ => inferInstance) (c.relaySlice_sq_integrable S)

/-- Lemma 5(i) for the actual probe on any finite prior of distinct codewords. -/
theorem lemma_5_part1_on_codewords [NeZero M] [NeZero K] (hIM : VectorIMMSE)
    (hn : 0 < n) (hinj : Function.Injective c.x) (S : ℝ)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let obs t := fun p : Fin M × V n × V n => ((c.x p.1, c.J S p), c.relayProbe S t p)
    let enc := (WithLp.toLp 2 : V n → EuclideanSpace ℝ (Fin n))
    let m t := (1 / (n : ℝ)) *
      ∫ p, nsq (c.Z S p - WithLp.ofLp ((μ[enc ∘ c.Z S | MeasurableSpace.comap (obs t) inferInstance]) p)) ∂μ
    let L t := (2 / (n : ℝ)) * ∫ f, awgnMI (c.relaySliceKernel S f) t ∂ρ
    ∀ t : ℝ, 0 < t → m t ≤ 1 / (1 + t) ∧ L t ≤ Real.log (1 + t) := by
  obtain ⟨hAnti, hI⟩ := c.relayProbe_conditionalIMMSE hIM hinj S π
  exact lemma_5_part1 hAnti (fun _ ht => c.relayProbe_conditionalMeanError_le_prior hn S ht π) hI

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
