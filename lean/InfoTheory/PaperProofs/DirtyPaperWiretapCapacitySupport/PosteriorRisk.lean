import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.VectorPowerCoordinates
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Disintegration.Integral
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Moments.Variance

/-! The Borel posterior mean attains the vector Bayes risk.
The comparison uses extended integrals, so a competitor need not have finite risk. -/

noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory Filter
open scoped Classical ENNReal
set_option maxHeartbeats 600000

variable {n : ℕ}
local notation "V" => Fin n → ℝ

theorem posterior_coordinate_risk (μ : Measure (V)) [IsProbabilityMeasure μ]
    (i : Fin n) (c : ℝ) :
    (∫⁻ x, ENNReal.ofReal ((x i - ∫ y, y i ∂μ)^2) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal ((x i - c)^2) ∂μ := by
  let X := fun x : V => x i
  have hx : Measurable X := measurable_pi_apply _
  by_cases h : Integrable (fun x => (X x - c)^2) μ
  · have hm : MemLp (fun x => X x - c) 2 μ :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr h
    have hx2 : MemLp X 2 μ := by
      simpa only [Pi.add_def, sub_add_cancel] using hm.add (memLp_const c)
    have hs : Integrable (fun x => (X x - ∫ y, X y ∂μ)^2) μ :=
      (hx2.sub (memLp_const _)).integrable_sq
    rw [← ofReal_integral_eq_lintegral_ofReal hs (Eventually.of_forall fun _ => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => sq_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hv := variance_le_expectation_sq (μ := μ) (X := fun x => X x - c) (by fun_prop)
    rw [variance_sub_const hx.aestronglyMeasurable, variance_eq_integral hx.aemeasurable] at hv
    exact hv
  · have htop := (lintegral_ofReal_ne_top_iff_integrable
      (μ := μ) (f := fun x => (X x - c)^2) (by fun_prop)
      (Eventually.of_forall fun _ => sq_nonneg _)).not.mpr h
    exact le_top.trans (not_ne_iff.mp htop).ge

def posteriorMeanVector (μ : Measure (V)) : V := fun i => ∫ y, y i ∂μ

theorem posterior_vector_risk (μ : Measure (V)) [IsProbabilityMeasure μ] (c : V) :
    (∫⁻ x, ENNReal.ofReal (blockPower (x - posteriorMeanVector μ)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (blockPower (x - c)) ∂μ := by
  have split (d : V) :
      (∫⁻ x, ENNReal.ofReal (blockPower (x - d)) ∂μ) =
        ∑ i, ∫⁻ x, ENNReal.ofReal ((x i - d i)^2) ∂μ := by
    rw [← lintegral_finsetSum _ (f := fun i (x : V) => ENNReal.ofReal ((x i - d i)^2))
      (fun i _ => by fun_prop)]
    apply lintegral_congr
    intro x
    exact ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)
  rw [split, split]
  exact Finset.sum_le_sum (fun i _ => posterior_coordinate_risk μ i (c i))

/-- Mean of the regular conditional distribution of the input given the output. -/
def blockPosteriorMean (J : Measure ((V) × (V))) [IsProbabilityMeasure J] (y : V) : V :=
  posteriorMeanVector ((J.map Prod.swap).condKernel y)

theorem blockPosteriorMean_measurable (J : Measure ((V) × (V))) [IsProbabilityMeasure J] :
    Measurable (blockPosteriorMean J) := by
  apply measurable_pi_iff.mpr
  intro i
  exact ((measurable_pi_apply i : Measurable (fun x : V => x i)).stronglyMeasurable.integral_kernel
    (κ := (J.map Prod.swap).condKernel)).measurable

theorem blockPosteriorMean_optimal (J : Measure ((V) × (V))) [IsProbabilityMeasure J]
    (g : (V) → (V)) (hg : Measurable g) :
    (∫⁻ z, ENNReal.ofReal (blockPower (z.1 - blockPosteriorMean J z.2)) ∂J) ≤
      ∫⁻ z, ENNReal.ofReal (blockPower (z.1 - g z.2)) ∂J := by
  let R := J.map Prod.swap
  have split (f : (V) → (V)) (hf : Measurable f) :
      (∫⁻ z, ENNReal.ofReal (blockPower (z.1 - f z.2)) ∂J) =
      ∫⁻ y, ∫⁻ x, ENNReal.ofReal (blockPower (x - f y)) ∂R.condKernel y ∂R.fst := by
    let L (z : (V) × (V)) := ENNReal.ofReal (blockPower (z.2 - f z.1))
    have hL : Measurable L := by
      unfold L blockPower
      apply ENNReal.measurable_ofReal.comp
      exact Finset.measurable_fun_sum _ fun i _ =>
        ((measurable_pi_apply i).comp (measurable_snd.sub (hf.comp measurable_fst))).pow_const 2
    exact (lintegral_map (μ := J) hL measurable_swap).symm.trans
      (Measure.lintegral_condKernel (ρ := R) hL).symm
  rw [split _ (blockPosteriorMean_measurable J), split _ hg]
  exact lintegral_mono (fun y => posterior_vector_risk (R.condKernel y) (g y))

theorem blockGainMMSE_eq_posteriorRisk (μ : Measure (V)) [IsProbabilityMeasure μ] (t : ℝ) :
    let J := blockGainJoint μ t
    letI : IsProbabilityMeasure J := by
      unfold J blockGainJoint
      exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
    blockGainMMSE μ t =
      ∫⁻ z, ENNReal.ofReal (blockPower (z.1 - blockPosteriorMean J z.2)) ∂J := by
  intro J
  have : IsProbabilityMeasure J := by
    unfold J blockGainJoint
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  apply le_antisymm
  · unfold blockGainMMSE
    apply iInf_le_of_le ⟨blockPosteriorMean J, blockPosteriorMean_measurable J⟩
    exact le_rfl
  · unfold blockGainMMSE
    exact le_iInf (fun g => blockPosteriorMean_optimal J g.val g.property)

/-- Coordinatewise conditional expectation of the input, as a random
vector on the joint input-output sample space. -/
def blockConditionalMean (J : Measure ((V) × (V))) (z : (V) × (V)) (i : Fin n) : ℝ :=
  J[(fun p => p.1 i) | MeasurableSpace.comap Prod.snd inferInstance] z

theorem blockGainMMSE_eq_conditionalMean (μ : Measure (V)) [IsProbabilityMeasure μ]
    (hp : Integrable blockPower μ) (t : ℝ) :
    blockGainMMSE μ t =
      ∫⁻ z, ENNReal.ofReal (blockPower (z.1 - blockConditionalMean (blockGainJoint μ t) z))
        ∂blockGainJoint μ t := by
  let J := blockGainJoint μ t
  have : IsProbabilityMeasure J := by
    unfold J blockGainJoint
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  have hfst : J.map Prod.fst = μ := by
    unfold J blockGainJoint
    rw [Measure.map_map measurable_fst (by fun_prop)]
    change (μ.prod (Measure.pi fun _ : Fin n => gaussianReal 0 1)).map Prod.fst = μ
    simp
  have he (i : Fin n) : (fun z => blockPosteriorMean J z.2 i) =ᵐ[J]
      fun z => blockConditionalMean J z i := by
    have hm : MemLp (fun x : V => x i) 2 μ :=
      (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).mpr
        (blockPower_coordinate_integrable μ hp i)
    have hi : Integrable (fun p => p.1 i) J :=
      (hm.comp_measurePreserving (show MeasurePreserving Prod.fst J μ from
        ⟨measurable_fst, hfst⟩)).integrable (by norm_num)
    exact (condExp_ae_eq_integral_condDistrib (μ := J) measurable_snd
      measurable_fst.aemeasurable (f := fun x : V => x i)
      (measurable_pi_apply i).stronglyMeasurable hi).symm
  rw [blockGainMMSE_eq_posteriorRisk]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.mpr he] with z hz
  have heq : blockPosteriorMean J z.2 = blockConditionalMean J z := funext hz
  exact congrArg (fun d => ENNReal.ofReal (blockPower (z.1 - d))) heq

open Lean in
run_cmd do
  for decl in #[``posterior_coordinate_risk, ``posterior_vector_risk,
      ``blockPosteriorMean_measurable, ``blockPosteriorMean_optimal, ``blockGainMMSE_eq_posteriorRisk,
      ``blockGainMMSE_eq_conditionalMean] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
