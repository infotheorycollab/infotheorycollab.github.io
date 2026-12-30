import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryState
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistorySufficiency
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeHistoryInformation
import InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverseSupport.RelayProbeKappa

/-! Sufficiency of the normalized history statistic in the actual relay experiment. -/

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse

/-- Before the first probe the history is empty and the joint law is the prior
with its independent, singleton history. -/
theorem relayProbeHistoryJoint_zero {n : ℕ} (μ : Measure (V n)) (u : ℝ) :
    relayProbeHistoryJoint 0 μ u = μ.prod (relayProbeHistoryNoise n 0) := by
  unfold relayProbeHistoryJoint
  rw [show (fun p : V n × (Fin 0 → V n) => (p.1, fun i => u • p.1 + p.2 i)) = id by
    funext p
    exact Prod.ext rfl (Subsingleton.elim _ _)]
  rw [Measure.map_id]

/-- The empty history has zero mutual information with the input. -/
theorem relayProbeHistory_information_zero {n : ℕ} (μ : Measure (V n))
    [IsProbabilityMeasure μ] (u : ℝ) :
    let J := relayProbeHistoryJoint 0 μ u
    klDiv J (μ.prod (J.map Prod.snd)) = 0 := by
  rw [relayProbeHistoryJoint_zero]
  change klDiv (μ.prod (relayProbeHistoryNoise n 0))
    (μ.prod ((μ.prod (relayProbeHistoryNoise n 0)).map Prod.snd)) = 0
  rw [Measure.map_snd_prod, measure_univ, one_smul, klDiv_self]

/-- Compressing the history preserves the state and input and produces the conditional
single-probe law in each state. -/
theorem relayProbeHistoryStateJoint_map_statistic {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ} (hj : 0 < j)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    (relayProbeHistoryStateJoint ρ κ j u).map
        (fun p => (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)) =
      ρ ⊗ₘ Kernel.ofFunOfCountable (fun f => awgnJoint (κ f) t) := by
  let O := Fin j → V n
  let U (p : V n × O) := (p.1, relayProbeHistoryStatistic p.2)
  let K := Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)
  let L := Kernel.ofFunOfCountable (fun f => awgnJoint (κ f) t)
  have hU : Measurable U :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  haveI : IsMarkovKernel K := ⟨fun f => by
    change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
  have hKL : K.map U = L := by
    ext f s hs
    rw [Kernel.map_apply _ hU]
    exact congrArg (fun μ : Measure (V n × V n) => μ s)
      (relayProbeHistoryJoint_map_statistic hj (κ f) hu)
  change (relayProbeHistoryStateJoint ρ κ j u).map (Prod.map id U) = ρ ⊗ₘ L
  rw [relayProbeHistoryStateJoint_eq_compProd, ← Measure.compProd_map hU, hKL]

/-- Posterior expectations in the full experiment condition on the actual relay
state and the normalized history statistic. -/
theorem relayProbeHistoryState_condExp_statistic {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ} (hj : 0 < j)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {f : V n → B} (hf : StronglyMeasurable f)
    (hInt : Integrable (fun p => f p.2.1) (relayProbeHistoryStateJoint ρ κ j u)) :
    let J := relayProbeHistoryStateJoint ρ κ j u
    let X := fun p : F × V n × (Fin j → V n) => (p.1, p.2.2)
    let m := (inferInstance : MeasurableSpace (F × (Fin j → V n))).comap X
    J[fun p => f p.2.1 | m] =ᵐ[J] fun p =>
      ∫ z, f z ∂awgnPosterior (κ p.1) t (relayProbeHistoryStatistic p.2.2) := by
  let J := relayProbeHistoryStateJoint ρ κ j u
  let X (p : F × V n × (Fin j → V n)) := (p.1, p.2.2)
  let Z (p : F × V n × (Fin j → V n)) := p.2.1
  let T (p : (F × V n) × (Fin j → V n)) :=
    (p.1.1, p.1.2, fun i => u • p.1.2 + p.2 i)
  let U (p : F × V n × (Fin j → V n)) := (X p, Z p)
  have hX : Measurable X := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hZ : Measurable Z := measurable_fst.comp measurable_snd
  have hU : Measurable U := hX.prodMk hZ
  have hT : Measurable T := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_relayProbeHistoryShift u).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  haveI : IsProbabilityMeasure J :=
    (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have hFst : (J.map U).fst = J.map X := by
    change (J.map U).map Prod.fst = _
    rw [Measure.map_map measurable_fst hU]
    rfl
  have hJoint : J.map U = J.map X ⊗ₘ relayProbeHistoryStatePosterior κ t := by
    rw [← hFst]
    exact relayProbeHistoryStateJoint_eq_posterior hj ρ κ hu
  have hPost := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ := J) hX hZ hJoint
  have hPostPull := ae_of_ae_map hX.aemeasurable hPost
  refine (condExp_ae_eq_integral_condDistrib hX hZ.aemeasurable hf hInt).trans ?_
  filter_upwards [hPostPull] with p hp
  rw [hp]
  rfl

theorem map_state_compProd_comap {F G E : Type*}
    [MeasurableSpace F] [MeasurableSpace G] [MeasurableSpace E]
    (ρ : Measure F) [IsFiniteMeasure ρ] (κ : Kernel G E) [IsMarkovKernel κ]
    {f : F → G} (hf : Measurable f) :
    (ρ ⊗ₘ κ.comap f hf).map (Prod.map f (id : E → E)) = (ρ.map f) ⊗ₘ κ := by
  have hT : Measurable (Prod.map f (id : E → E)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  refine Measure.ext_of_lintegral _ fun L hL => ?_
  have hLF : Measurable (fun p : F × E => L (Prod.map f id p)) := hL.comp hT
  have hLI : Measurable (fun g => ∫⁻ z, L (g, z) ∂(κ g)) := hL.lintegral_kernel_prod_right'
  rw [lintegral_map hL hT, Measure.lintegral_compProd hLF,
    Measure.lintegral_compProd hL, lintegral_map hLI hf] <;> rfl

/-- The exact posterior of a scalar probe at each point in the finite old state. -/
noncomputable def relayProbeStatePosterior {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] (t : ℝ) : Kernel (F × V n) (V n) where
  toFun a := awgnPosterior (κ a.1) t a.2
  measurable' := measurable_from_prod_countable_right fun f => (awgnPosterior (κ f) t).measurable

instance {F : Type*} [MeasurableSpace F] [Countable F] [MeasurableSingletonClass F] {n : ℕ}
    (κ : Kernel F (V n)) [IsMarkovKernel κ] (t : ℝ) :
    IsMarkovKernel (relayProbeStatePosterior κ t) := ⟨fun a => by
  change IsProbabilityMeasure (awgnPosterior (κ a.1) t a.2)
  infer_instance⟩

/-- The actual history posterior factors through its normalized statistic, and the
compressed experiment disintegrates using the ordinary one-probe posterior. -/
theorem relayProbeHistoryState_disintegrate_statistic {F : Type*} [MeasurableSpace F]
    [Countable F] [MeasurableSingletonClass F] {n j : ℕ} (hj : 0 < j)
    (ρ : Measure F) [IsProbabilityMeasure ρ] (κ : Kernel F (V n)) [IsMarkovKernel κ]
    {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u) :
    let J := relayProbeHistoryStateJoint ρ κ j u
    let T := fun p : F × V n × (Fin j → V n) => ((p.1, relayProbeHistoryStatistic p.2.2), p.2.1)
    let Q := J.map T
    Q = Q.fst ⊗ₘ relayProbeStatePosterior κ t := by
  let H := Fin j → V n
  let J := relayProbeHistoryStateJoint ρ κ j u
  let U (p : F × V n × H) := ((p.1, p.2.2), p.2.1)
  let T (p : F × V n × H) := ((p.1, relayProbeHistoryStatistic p.2.2), p.2.1)
  let Y (p : F × H) := (p.1, relayProbeHistoryStatistic p.2)
  let JH := J.map U
  let R := relayProbeStatePosterior κ t
  have hU : Measurable U := (measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
    (measurable_fst.comp measurable_snd)
  have hY : Measurable Y :=
    measurable_fst.prodMk (measurable_relayProbeHistoryStatistic.comp measurable_snd)
  have hYI : Measurable (Prod.map Y (id : V n → V n)) :=
    (hY.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure J := by
    haveI : IsMarkovKernel (Kernel.ofFunOfCountable (fun f => relayProbeHistoryJoint j (κ f) u)) :=
      ⟨fun f => by
        change IsProbabilityMeasure (relayProbeHistoryJoint j (κ f) u)
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_relayProbeHistoryShift u).aemeasurable).2 inferInstance⟩
    change IsProbabilityMeasure (relayProbeHistoryStateJoint ρ κ j u)
    rw [relayProbeHistoryStateJoint_eq_compProd]
    infer_instance
  haveI : IsProbabilityMeasure JH :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).2 inferInstance
  haveI : IsProbabilityMeasure JH.fst :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).2 inferInstance
  have hPost : relayProbeHistoryStatePosterior (j := j) κ t = R.comap Y hY := by
    ext a s hs
    rfl
  have hDis : JH = JH.fst ⊗ₘ R.comap Y hY := by
    rw [← hPost]
    exact relayProbeHistoryStateJoint_eq_posterior hj ρ κ hu
  have hMap : J.map T = (JH.fst.map Y) ⊗ₘ R := by
    calc
      _ = JH.map (Prod.map Y id) := by
        change J.map T = (J.map U).map (Prod.map Y id)
        rw [Measure.map_map hYI hU] <;> rfl
      _ = (JH.fst ⊗ₘ R.comap Y hY).map (Prod.map Y id) :=
        congrArg (fun J => J.map (Prod.map Y id)) hDis
      _ = _ := map_state_compProd_comap JH.fst R hY
  change J.map T = (J.map T).fst ⊗ₘ R
  rw [hMap, Measure.fst_compProd]

namespace RelayCode

variable {n M K : ℕ} (c : RelayCode n M K)

/-- The normalized history yields the original probe joint law under any finite
relay prior, including the exact relay index and observation. -/
theorem relayProbeHistory_stateStatistic_prior [NeZero M] [NeZero K]
    (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    (relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u).map
        (fun p => (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)) =
      μ.map (fun p => ((p.1, c.J S p), c.Z S p, c.relayProbe S t p)) := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  haveI : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff
      (measurable_fst.prodMk (c.measurable_J S)).aemeasurable).2 inferInstance
  change (relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u).map
      (fun p => (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)) =
    μ.map (fun p => ((p.1, c.J S p), c.Z S p, c.relayProbe S t p))
  rw [relayProbeHistoryStateJoint_map_statistic hj ρ (c.relaySliceKernel S) hu,
    c.relayProbe_jointLaw_prior S t π] <;> rfl

/-- The squared-error risk of any measurable state and probe estimator is preserved
when the estimator is evaluated on the normalized history statistic. -/
theorem relayProbeHistory_riskStatistic_prior [NeZero M] [NeZero K]
    (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π]
    {est : (Fin M × Fin K) × V n → V n} (hEst : Measurable est) :
    let μ := priorLaw n π
    let ρ := μ.map (fun p => (p.1, c.J S p))
    let J := relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u
    (∫ p, nsq (p.2.1 - est (p.1, relayProbeHistoryStatistic p.2.2)) ∂J) =
      ∫ p, nsq (c.Z S p - est ((p.1, c.J S p), c.relayProbe S t p)) ∂μ := by
  let μ := priorLaw n π
  let ρ := μ.map (fun p => (p.1, c.J S p))
  let J := relayProbeHistoryStateJoint ρ (c.relaySliceKernel S) j u
  let T (p : (Fin M × Fin K) × V n × (Fin j → V n)) :=
    (p.1, p.2.1, relayProbeHistoryStatistic p.2.2)
  let B (p : Fin M × V n × V n) := ((p.1, c.J S p), c.Z S p, c.relayProbe S t p)
  let D (p : (Fin M × Fin K) × V n × V n) := nsq (p.2.1 - est (p.1, p.2.2))
  have hT : Measurable T := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk (measurable_relayProbeHistoryStatistic.comp
      (measurable_snd.comp measurable_snd)))
  have hProbe : Measurable (c.relayProbe S t) :=
    ((measurable_const (a := Real.sqrt t)).smul (c.measurable_Z S)).add
      (measurable_snd.comp measurable_snd)
  have hB : Measurable B := (measurable_fst.prodMk (c.measurable_J S)).prodMk
    ((c.measurable_Z S).prodMk hProbe)
  have hD : Measurable D := measurable_nsq.comp ((measurable_fst.comp measurable_snd).sub
    (hEst.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))))
  change (∫ p, D (T p) ∂J) = ∫ p, D (B p) ∂μ
  rw [← integral_map hT.aemeasurable hD.aestronglyMeasurable,
    c.relayProbeHistory_stateStatistic_prior S hj hu π,
    integral_map hB.aemeasurable hD.aestronglyMeasurable]

/-- The conditional information in the actual Gaussian history is finite and agrees
with the paper's single-probe information at the accumulated SNR. -/
theorem relayProbeHistory_information_prior [NeZero M] [NeZero K]
    (S : ℝ) {j : ℕ} (hj : 0 < j) {t u : ℝ} (hu : Real.sqrt t = Real.sqrt (j : ℝ) * u)
    (π : Measure (Fin M)) [IsProbabilityMeasure π] :
    let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
    let I (f : Fin M × Fin K) :=
      let κ := c.relaySliceKernel S f
      let J := relayProbeHistoryJoint j κ u
      klDiv J (κ.prod (J.map Prod.snd))
    (∫⁻ f, I f ∂ρ) ≠ ⊤ ∧
      (2 / (n : ℝ)) * (∫⁻ f, I f ∂ρ).toReal = c.relayProbeInformation_prior S t π := by
  let ρ := (priorLaw n π).map (fun p => (p.1, c.J S p))
  let I (f : Fin M × Fin K) :=
    let κ := c.relaySliceKernel S f
    let J := relayProbeHistoryJoint j κ u
    klDiv J (κ.prod (J.map Prod.snd))
  let scalarInfo (f : Fin M × Fin K) := klDiv (c.relayProbeKernel S t f)
    ((c.relaySliceKernel S f).prod (awgnMarg (c.relaySliceKernel S f) t))
  have hEq (f : Fin M × Fin K) : I f = scalarInfo f :=
    relayProbeHistory_information_eq hj (c.relaySliceKernel S f) hu
  obtain ⟨hFin, hAve⟩ := c.relayProbe_conditionalInformation_finite S t π
  change (∫⁻ f, I f ∂ρ) ≠ ⊤ ∧
    (2 / (n : ℝ)) * (∫⁻ f, I f ∂ρ).toReal = c.relayProbeInformation_prior S t π
  rw [lintegral_congr hEq]
  exact ⟨hFin, congrArg ((2 / (n : ℝ)) * ·) hAve⟩

end RelayCode
end InfoTheory.PaperProofs.GaussianPrimitiveRelayStrictConverse
