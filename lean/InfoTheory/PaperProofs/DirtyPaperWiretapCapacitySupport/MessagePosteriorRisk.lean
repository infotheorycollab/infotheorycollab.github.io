import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PosteriorRisk
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.StateEstimation
import Mathlib.Probability.Kernel.Disintegration.Unique

/-! The conditional risk in the derivative as one squared-error expectation.
The finite message may have zero-probability letters. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped Classical ENNReal ProbabilityTheory
set_option maxHeartbeats 800000

variable {M : Type*} [MeasurableSpace M] {n : ℕ}
local notation "V" => Fin n → ℝ

/-- Actual joint law of ((M,W),T), adding independent noise given T. -/
def messageObservationJoint (μ : Measure (M × (V))) (t : ℝ) :=
  (sampleGainJoint μ Prod.snd measurable_snd t).map
    (fun z => ((z.1.1, z.2), z.1.2))

instance messageObservationJoint_probability (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) : IsProbabilityMeasure (messageObservationJoint μ t) := by
  unfold messageObservationJoint
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

theorem messageObservationJoint_marginals (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) :
    (messageObservationJoint μ t).fst = messageGainLaw μ t ∧
    (messageObservationJoint μ t).snd = μ.snd := by
  have ha : Measurable (fun z : (M × (V)) × (V) => ((z.1.1, z.2), z.1.2)) := by fun_prop
  constructor
  · rw [messageObservationJoint, Measure.fst, Measure.map_map measurable_fst ha]
    have h := sampleGainJoint_map μ Prod.snd measurable_snd t Prod.fst measurable_fst
    rw [show (fun x : M × (V) => (x.1,x.2)) = id from rfl, Measure.map_id] at h
    exact h
  · rw [messageObservationJoint, Measure.snd, Measure.map_map measurable_snd ha]
    have h : (sampleGainJoint μ Prod.snd measurable_snd t).fst.snd = μ.snd := by
      unfold sampleGainJoint
      rw [Measure.fst_compProd]
    rw [Measure.snd, Measure.fst, Measure.map_map measurable_snd measurable_fst] at h
    exact h

variable [Fintype M] [MeasurableSingletonClass M]

/-- Conditional joint observation-input distribution, one Gaussian law per message. -/
def messageObservationKernel (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) : Kernel M ((V) × (V)) :=
  ⟨fun m => (blockGainJoint (μ.condKernel m) t).map Prod.swap, measurable_of_countable _⟩

instance messageObservationKernel_markov (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) : IsMarkovKernel (messageObservationKernel μ t) := by
  constructor
  intro m
  change IsProbabilityMeasure ((blockGainJoint (μ.condKernel m) t).map Prod.swap)
  rw [blockGainJoint_compProd]
  exact (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance

theorem messageObservation_joint_split (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) :
    messageObservationJoint μ t =
      (μ.fst ⊗ₘ messageObservationKernel μ t).map MeasurableEquiv.prodAssoc.symm := by
  let A := fun z : (M × (V)) × (V) => ((z.1.1,z.2),z.1.2)
  have ha : Measurable A := by unfold A; fun_prop
  let e : M × (V) × (V) ≃ᵐ (M × (V)) × (V) := MeasurableEquiv.prodAssoc.symm
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  change (∫⁻ z, f z ∂(sampleGainJoint μ Prod.snd measurable_snd t).map A) =
    (∫⁻ z, f z ∂(μ.fst ⊗ₘ messageObservationKernel μ t).map e)
  rw [lintegral_map hf ha, lintegral_map hf e.measurable, sampleGainJoint]
  change (∫⁻ z, (f ∘ A) z ∂(μ ⊗ₘ (messageGainKernel n t).comap Prod.snd measurable_snd)) =
    (∫⁻ z, (f ∘ e) z ∂(μ.fst ⊗ₘ messageObservationKernel μ t))
  conv_lhs => rw [← μ.disintegrate μ.condKernel]
  rw [Measure.lintegral_compProd (hf.comp ha),
    Measure.lintegral_compProd ((hf.comp ha).lintegral_kernel_prod_right'
      (κ := (messageGainKernel n t).comap Prod.snd measurable_snd)),
    Measure.lintegral_compProd (hf.comp e.measurable)]
  apply lintegral_congr
  intro m
  change _ = ∫⁻ z, f ((m,z.1),z.2) ∂(blockGainJoint (μ.condKernel m) t).map Prod.swap
  have h : Measurable (fun z : (V) × (V) => f ((m,z.1),z.2)) := by fun_prop
  rw [lintegral_map h measurable_swap, blockGainJoint_compProd]
  exact (Measure.lintegral_compProd (μ := μ.condKernel m) (κ := messageGainKernel n t)
    (f := fun x : (V) × (V) => f ((m,x.2),x.1)) (h.comp measurable_swap)).symm

theorem messageObservation_disintegrate (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (t : ℝ) :
    messageObservationJoint μ t =
      (μ.fst ⊗ₘ (messageObservationKernel μ t).fst) ⊗ₘ
        (messageObservationKernel μ t).condKernel := by
  rw [messageObservation_joint_split, ← Measure.compProd_assoc, Kernel.disintegrate]

/-- The conditional mean given the full observation equals the posterior
computed with the correct message-specific prior. -/
theorem messageObservation_posterior (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) (t : ℝ) :
    let J := messageObservationJoint μ t
    statePosterior J =ᵐ[J] fun z =>
      posteriorMeanVector ((messageObservationKernel μ t).condKernel z.1) := by
  intro J
  let K := messageObservationKernel μ t
  have hj : J = (μ.fst ⊗ₘ K.fst) ⊗ₘ K.condKernel := messageObservation_disintegrate μ t
  have hk : condDistrib Prod.snd Prod.fst J =ᵐ[J.map Prod.fst] K.condKernel := by
    apply condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_fst measurable_snd
    rw [show (fun x : (M × (V)) × (V) => (x.1,x.2)) = id from rfl, Measure.map_id]
    have hh : J.fst = μ.fst ⊗ₘ K.fst := by rw [hj, Measure.fst_compProd]
    change J = J.fst ⊗ₘ K.condKernel
    rw [hh]
    exact hj
  have hcoord (i : Fin n) : (fun z => statePosterior J z i) =ᵐ[J]
      fun z => ∫ x, x i ∂condDistrib Prod.snd Prod.fst J z.1 := by
    have hx : MemLp (fun x : V => x i) 2 μ.snd :=
      (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
        (blockPower_coordinate_integrable _ hp i)
    have hi : Integrable (fun z => z.2 i) J :=
      (hx.comp_measurePreserving
        (show MeasurePreserving Prod.snd J μ.snd from
          ⟨measurable_snd, (messageObservationJoint_marginals μ t).2⟩)).integrable (by norm_num)
    exact condExp_ae_eq_integral_condDistrib (μ := J) measurable_fst
      measurable_snd.aemeasurable (f := fun x : V => x i)
      (measurable_pi_apply i).stronglyMeasurable hi
  filter_upwards [ae_all_iff.mpr hcoord, ae_of_ae_map measurable_fst.aemeasurable hk] with z hz he
  funext i
  exact (hz i).trans (congrArg (fun ν : Measure (V) => ∫ x, x i ∂ν) he)

/-- Extended posterior risk decomposes as the exact weighted sum of the
individual channel risks. -/
theorem messageObservation_risk_sum (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) (t : ℝ) :
    let J := messageObservationJoint μ t
    (∫⁻ z, ENNReal.ofReal (blockPower (z.2 - statePosterior J z)) ∂J) =
      ∑ m, μ.fst {m} * blockGainMMSE (μ.condKernel m) t := by
  intro J
  let K := messageObservationKernel μ t
  let f := fun z : M × (V) => posteriorMeanVector (K.condKernel z)
  have hf : Measurable f := by
    apply measurable_pi_iff.mpr
    intro i
    exact ((measurable_pi_apply i : Measurable (fun x : V => x i)).stronglyMeasurable.integral_kernel
      (κ := K.condKernel)).measurable
  let L := fun z : (M × (V)) × (V) => ENNReal.ofReal (blockPower (z.2 - f z.1))
  have hL : Measurable L := by unfold L blockPower; fun_prop
  have he : (∫⁻ z, ENNReal.ofReal (blockPower (z.2 - statePosterior J z)) ∂J) =
      ∫⁻ z, L z ∂J := by
    apply lintegral_congr_ae
    filter_upwards [messageObservation_posterior μ hp t] with z hz
    exact congrArg (fun w => ENNReal.ofReal (blockPower (z.2 - w))) hz
  let e : M × (V) × (V) ≃ᵐ (M × (V)) × (V) := MeasurableEquiv.prodAssoc.symm
  have hj : J = (μ.fst ⊗ₘ K).map e := messageObservation_joint_split μ t
  rw [he, hj, lintegral_map hL e.measurable,
    Measure.lintegral_compProd (f := fun z => L (e z)) (hL.comp e.measurable),
    lintegral_fintype]
  apply Finset.sum_congr rfl
  intro m _
  rw [mul_comm]
  congr 1
  let B := blockGainJoint (μ.condKernel m) t
  have : IsProbabilityMeasure B := by unfold B; rw [blockGainJoint_compProd]; infer_instance
  have hk : (fun y => K.condKernel (m,y)) =ᵐ[B.map Prod.snd] (B.map Prod.swap).condKernel := by
    have hh := Kernel.condKernel_apply_eq_condKernel K m
    rw [Kernel.fst_apply] at hh
    change (fun y => K.condKernel (m,y)) =ᵐ[(B.map Prod.swap).map Prod.fst]
      (B.map Prod.swap).condKernel at hh
    rw [Measure.map_map measurable_fst measurable_swap] at hh
    exact hh
  have h : Measurable (fun z => L (e (m,z))) := hL.comp (e.measurable.comp measurable_prodMk_left)
  change (∫⁻ z, L (e (m,z)) ∂B.map Prod.swap) = _
  rw [lintegral_map h measurable_swap, blockGainMMSE_eq_posteriorRisk]
  apply lintegral_congr_ae
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable hk] with z hz
  exact congrArg (fun ν => ENNReal.ofReal (blockPower (z.1 - posteriorMeanVector ν))) hz

/-- One coordinatewise conditional expectation given the message and the
Gaussian observation, on the actual joint law. -/
theorem messageGainRisk_eq_conditionalMean (μ : Measure (M × (V))) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ.snd) (t : ℝ) :
    let J := messageObservationJoint μ t
    messageGainRisk μ t = (∫ z, blockPower (z.2 - statePosterior J z) ∂J) / n := by
  intro J
  have hx (i : Fin n) : MemLp (fun z => z.2 i) 2 J := by
    have h : MemLp (fun x : V => x i) 2 μ.snd :=
      (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
        (blockPower_coordinate_integrable _ hp i)
    exact h.comp_measurePreserving (show MeasurePreserving Prod.snd J μ.snd from
      ⟨measurable_snd, (messageObservationJoint_marginals μ t).2⟩)
  have hy (i : Fin n) : MemLp (fun z => statePosterior J z i) 2 J :=
    (hx i).condExp (by norm_num)
  have hi : Integrable (fun z => blockPower (z.2 - statePosterior J z)) J :=
    integrable_finsetSum _ fun i _ => ((hx i).sub (hy i)).integrable_sq
  have h0 : ∀ᵐ z ∂J, 0 ≤ blockPower (z.2 - statePosterior J z) :=
    Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h := messageObservation_risk_sum μ hp t
  dsimp only at h
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at h
  have hne : (∑ m, μ.fst {m} * blockGainMMSE (μ.condKernel m) t) ≠ ⊤ := by
    rw [← h]
    exact ENNReal.ofReal_ne_top
  have hfin := ENNReal.sum_ne_top.mp hne
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg_of_ae h0), ENNReal.toReal_sum hfin] at hr
  simp only [ENNReal.toReal_mul] at hr
  exact congrArg (fun x : ℝ => x / n) hr.symm

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Transfer the posterior risk back to the sample carrying the state and seed. -/
theorem messageObservationJoint_sample (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (m : Ω → M) (hm : Measurable m) (t : ℝ) :
    messageObservationJoint (μ.map fun x => (m x,T x)) t =
      (sampleGainJoint μ T hT t).map (fun z => ((m z.1,z.2), T z.1)) := by
  let F := fun x => (m x,T x)
  have hf : Measurable F := hm.prodMk hT
  have : IsProbabilityMeasure (μ.map F) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
  have hh := sampleGainJoint_map (μ.map F) Prod.snd measurable_snd t id measurable_id
  rw [show (Prod.map id id : (M × (V)) × (V) → (M × (V)) × (V)) = id from rfl,
    Measure.map_id, Measure.map_map (by fun_prop) hf] at hh
  have h : (sampleGainJoint μ T hT t).map (Prod.map F id) =
      sampleGainJoint (μ.map F) Prod.snd measurable_snd t := by
    rw [hh]
    exact sampleGainJoint_map μ T hT t F hf
  change messageObservationJoint (μ.map F) t = _
  rw [messageObservationJoint, ← h, Measure.map_map (by fun_prop) (hf.prodMap measurable_id)]
  rfl

theorem messageGainRisk_attained (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → V) (hT : Measurable T) (m : Ω → M) (hm : Measurable m) (t : ℝ)
    (hp : Integrable blockPower (μ.map T)) :
    let ν := μ.map fun x => (m x,T x)
    letI : IsProbabilityMeasure ν :=
      (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
    ∃ f : M × (V) → V, Measurable f ∧
      Integrable (fun z => blockPower (T z.1 - f (m z.1,z.2))) (sampleGainJoint μ T hT t) ∧
      (∫ z, blockPower (T z.1 - f (m z.1,z.2)) ∂sampleGainJoint μ T hT t) / n =
        messageGainRisk ν t := by
  intro ν
  have : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff (hm.prodMk hT).aemeasurable).mpr inferInstance
  let J := messageObservationJoint ν t
  have hp' : Integrable blockPower ν.snd := by
    unfold ν
    rw [Measure.snd, Measure.map_map measurable_snd (hm.prodMk hT)]
    exact hp
  have hi (i : Fin n) : StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance]
      (fun z => statePosterior J z i) := stronglyMeasurable_condExp
  have h : Measurable[MeasurableSpace.comap Prod.fst inferInstance] (statePosterior J) := by
    let : MeasurableSpace ((M × (V)) × (V)) := MeasurableSpace.comap Prod.fst inferInstance
    exact measurable_pi_iff.mpr (fun i => (hi i).measurable)
  obtain ⟨f,hf,he⟩ := h.exists_eq_measurable_comp
  have hx (i : Fin n) : MemLp (fun z => z.2 i) 2 J := by
    have h2 : MemLp (fun x : V => x i) 2 ν.snd :=
      (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
        (blockPower_coordinate_integrable _ hp' i)
    exact h2.comp_measurePreserving (show MeasurePreserving Prod.snd J ν.snd from
      ⟨measurable_snd, (messageObservationJoint_marginals ν t).2⟩)
  have hy (i : Fin n) : MemLp (fun z => statePosterior J z i) 2 J :=
    (hx i).condExp (by norm_num)
  rw [he] at hy
  have hi' : Integrable (fun z => blockPower (z.2 - f z.1)) J :=
    integrable_finsetSum _ fun i _ => ((hx i).sub (hy i)).integrable_sq
  have hj : J = (sampleGainJoint μ T hT t).map (fun z => ((m z.1,z.2), T z.1)) :=
    messageObservationJoint_sample μ T hT m hm t
  have hr := messageGainRisk_eq_conditionalMean ν hp' t
  change messageGainRisk ν t = (∫ z, blockPower (z.2 - statePosterior J z) ∂J) / n at hr
  rw [he] at hr
  change messageGainRisk ν t = (∫ z, blockPower (z.2 - f z.1) ∂J) / n at hr
  rw [hj] at hr hi'
  have ha : Measurable (fun z : Ω × (V) => ((m z.1,z.2), T z.1)) := by fun_prop
  have hb : Measurable (fun z : (M × (V)) × (V) => blockPower (z.2 - f z.1)) := by
    unfold blockPower
    fun_prop
  rw [integral_map ha.aemeasurable hb.aestronglyMeasurable] at hr
  exact ⟨f,hf,hi'.comp_measurable ha,hr.symm⟩

open Lean in
run_cmd do
  for decl in #[``messageGainRisk_attained, ``messageObservationJoint_marginals, ``messageObservation_disintegrate,
      ``messageObservation_posterior, ``messageObservation_risk_sum,
      ``messageGainRisk_eq_conditionalMean] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
