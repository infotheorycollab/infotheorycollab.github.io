import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.MessageChannelChain
import InfoTheory.PaperProofs.MimoIcConstantDofSupport.ScaledGaussianEntropy
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Gaussian references with arbitrary observation-dependent centers. -/
noncomputable section
namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
open MeasureTheory ProbabilityTheory InformationTheory
open InfoTheory.PaperProofs.MimoIcConstantDof
open InfoTheory.PaperProofs.RdpFisherWassersteinLaw
open scoped Classical ENNReal NNReal ProbabilityTheory
set_option maxHeartbeats 700000

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
local notation "V" => Fin n → ℝ

def gaussianRefDensity (m : Ω → V) (u : ℝ) (z : Ω × (V)) : ℝ≥0∞ :=
  ENNReal.ofReal (vectorGaussianPDF (m z.1) u.toNNReal z.2)

theorem gaussianRefDensity_measurable (m : Ω → V) (hm : Measurable m) (u : ℝ) :
    Measurable (gaussianRefDensity m u) := by
  unfold gaussianRefDensity vectorGaussianPDF
  fun_prop

def gaussianRefJoint (ν : Measure Ω) (m : Ω → V) (u : ℝ) :=
  (ν.prod volume).withDensity (gaussianRefDensity m u)

theorem gaussianRefJoint_eq (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : Ω → V) (hm : Measurable m) {u : ℝ} (hu : 0 < u)
    (K : Kernel Ω (V)) [IsMarkovKernel K]
    (hK : ∀ x, K x = vectorGaussian (m x) u.toNNReal) :
    gaussianRefJoint ν m u = ν ⊗ₘ K := by
  ext s hs
  rw [gaussianRefJoint, withDensity_apply _ hs, ← lintegral_indicator hs,
    lintegral_prod _ (((gaussianRefDensity_measurable m hm u).indicator hs).aemeasurable),
    Measure.compProd_apply hs]
  apply lintegral_congr
  intro x
  rw [hK, vectorGaussian_eq_withDensity _ (Real.toNNReal_pos.mpr hu).ne',
    withDensity_apply _ (measurable_prodMk_left hs), ← lintegral_indicator (measurable_prodMk_left hs)]
  rfl

theorem gaussianRefJoint_probability (ν : Measure Ω) [IsProbabilityMeasure ν]
    (m : Ω → V) (hm : Measurable m) {u : ℝ} (hu : 0 < u) :
    IsProbabilityMeasure (gaussianRefJoint ν m u) := by
  constructor
  rw [gaussianRefJoint, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (gaussianRefDensity_measurable m hm u).aemeasurable]
  have h (x : Ω) : ∫⁻ y, gaussianRefDensity m u (x,y) = 1 := by
    have e := measure_univ (μ := vectorGaussian (m x) u.toNNReal)
    rw [vectorGaussian_eq_withDensity _ (Real.toNNReal_pos.mpr hu).ne',
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at e
    exact e
  simp_rw [h]
  simp

theorem gaussianRefJoint_const (ν : Measure Ω) [IsProbabilityMeasure ν]
    (a : V) {u : ℝ} (hu : 0 < u) :
    gaussianRefJoint ν (fun _ => a) u = ν.prod (vectorGaussian a u.toNNReal) := by
  rw [gaussianRefJoint_eq ν _ measurable_const hu (Kernel.const _ (vectorGaussian a u.toNNReal))
    (fun _ => rfl), Measure.compProd_const]

theorem gaussianRefJoint_channel (μ : Measure (V)) [IsProbabilityMeasure μ] (t : ℝ) :
    gaussianRefJoint μ (fun x => Real.sqrt t • x) 1 = blockGainJoint μ t := by
  rw [blockGainJoint_compProd]
  apply gaussianRefJoint_eq μ _ (by fun_prop) zero_lt_one
  intro x
  rw [Real.toNNReal_one]
  exact standardGaussianObservationKernel_apply (Real.sqrt t) x

def gaussianRefCost (m : Ω → V) (u : ℝ) (z : Ω × (V)) :=
  (n : ℝ)/2 * Real.log (2 * Real.pi * u) + blockPower (z.2 - m z.1) / (2*u)

theorem gaussianRefDensity_log (m : Ω → V) {u : ℝ} (hu : 0 < u) (z : Ω × (V)) :
    0 < gaussianRefDensity m u z ∧
    Real.log (gaussianRefDensity m u z).toReal = -gaussianRefCost m u z := by
  have hp : 0 < vectorGaussianPDF (m z.1) u.toNNReal z.2 :=
    Finset.prod_pos fun i _ => gaussianPDFReal_pos _ _ _ (Real.toNNReal_pos.mpr hu).ne'
  refine ⟨ENNReal.ofReal_pos.mpr hp, ?_⟩
  rw [gaussianRefDensity, ENNReal.toReal_ofReal hp.le]
  have he : vectorGaussianPDF (m z.1) u.toNNReal z.2 =
      vectorGaussianPDF (0 : V) (⟨u,hu.le⟩ : ℝ≥0) (z.2 - m z.1) := by
    have hv : u.toNNReal = (⟨u,hu.le⟩ : ℝ≥0) := NNReal.eq (Real.coe_toNNReal _ hu.le)
    rw [hv]
    simp only [vectorGaussianPDF, gaussianPDFReal, Pi.zero_apply, Pi.sub_apply, sub_zero]
  rw [he, ← neg_eq_iff_eq_neg, scaled_vector_gaussian_log_density u hu, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  unfold gaussianRefCost blockPower
  ring

/-- Conditional KL against a Gaussian regression kernel, with all integrability
conditions explicit. -/
theorem gaussianRefJoint_KL (J : Measure (Ω × (V))) [IsProbabilityMeasure J]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m : Ω → V) (hm : Measurable m)
    {u : ℝ} (hu : 0 < u) (hac : J ≪ ν.prod volume)
    (hent : Integrable (llr J (ν.prod volume)) J)
    (he : Integrable (fun z => blockPower (z.2 - m z.1)) J) :
    klDiv J (gaussianRefJoint ν m u) ≠ ⊤ ∧
    (klDiv J (gaussianRefJoint ν m u)).toReal =
      (∫ z, llr J (ν.prod volume) z ∂J) + (n : ℝ)/2 * Real.log (2*Real.pi*u) +
      (∫ z, blockPower (z.2 - m z.1) ∂J) / (2*u) := by
  let R := gaussianRefJoint ν m u
  have : IsProbabilityMeasure R := gaussianRefJoint_probability ν m hm hu
  have hf := gaussianRefDensity_measurable m hm u
  have hr : R ≪ ν.prod volume := withDensity_absolutelyContinuous _ _
  have hj : J ≪ R := hac.trans (withDensity_absolutelyContinuous' hf.aemeasurable
    (ae_of_all _ fun x => (gaussianRefDensity_log m hu x).1.ne'))
  have hlog : llr J R =ᵐ[J] llr J (ν.prod volume) + gaussianRefCost m u := by
    filter_upwards [llr_chain J R (ν.prod volume) hj hr,
      hac (llr_withDensity (ν.prod volume) hf)] with x hx hy
    change llr R (ν.prod volume) x = _ at hy
    rw [Pi.add_apply, hx, Pi.add_apply, hy, (gaussianRefDensity_log m hu x).2]
    ring
  have hc : Integrable (gaussianRefCost m u) J :=
    (integrable_const _).add (he.div_const _)
  refine ⟨klDiv_ne_top_iff.mpr ⟨hj, (hent.add hc).congr hlog.symm⟩, ?_⟩
  change (klDiv J R).toReal = _
  rw [toReal_klDiv_of_measure_eq hj (by simp), integral_congr_ae hlog,
    integral_add' hent hc]
  unfold gaussianRefCost
  rw [integral_add (integrable_const _) (he.div_const _), integral_div, integral_const,
    probReal_univ, one_smul, add_assoc]

/-- Changing both the predictor and variance of a Gaussian reference. -/
theorem gaussianRefJoint_change (J : Measure (Ω × (V))) [IsProbabilityMeasure J]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m f : Ω → V)
    (hm : Measurable m) (hf : Measurable f) {u : ℝ} (hu : 0 < u)
    (hk : klDiv J (gaussianRefJoint ν m 1) ≠ ⊤)
    (he : Integrable (fun z => blockPower (z.2 - m z.1)) J)
    (he' : Integrable (fun z => blockPower (z.2 - f z.1)) J) :
    klDiv J (gaussianRefJoint ν f u) ≠ ⊤ ∧
    (klDiv J (gaussianRefJoint ν f u)).toReal =
      (klDiv J (gaussianRefJoint ν m 1)).toReal + (n : ℝ)/2 * Real.log u +
      (∫ z, blockPower (z.2 - f z.1) ∂J) / (2*u) -
      (∫ z, blockPower (z.2 - m z.1) ∂J) / 2 := by
  let R := gaussianRefJoint ν m 1
  have : IsProbabilityMeasure R := gaussianRefJoint_probability ν m hm zero_lt_one
  change klDiv J R ≠ ⊤ at hk
  obtain ⟨hj,hj'⟩ := klDiv_ne_top_iff.mp hk
  have hr : R ≪ ν.prod volume := withDensity_absolutelyContinuous _ _
  have hac := hj.trans hr
  have hc : Integrable (gaussianRefCost m 1) J :=
    (integrable_const _).add (he.div_const _)
  have hent : Integrable (llr J (ν.prod volume)) J := by
    apply (hj'.sub hc).congr
    filter_upwards [llr_chain J R (ν.prod volume) hj hr,
      hac (llr_withDensity (ν.prod volume) (gaussianRefDensity_measurable m hm 1))] with x hx hy
    change llr R (ν.prod volume) x = _ at hy
    rw [Pi.sub_apply, hx, Pi.add_apply, hy, (gaussianRefDensity_log m zero_lt_one x).2, sub_eq_add_neg]
  obtain ⟨hfin, hnew⟩ := gaussianRefJoint_KL J ν f hf hu hac hent he'
  have hold := (gaussianRefJoint_KL J ν m hm zero_lt_one hac hent he).2
  refine ⟨hfin, ?_⟩
  rw [hold, hnew, Real.log_mul (show 2 * Real.pi ≠ 0 by positivity) hu.ne']
  simp only [mul_one]
  ring

open Lean in
run_cmd do
  for decl in #[``gaussianRefJoint_change, ``gaussianRefJoint_KL, ``gaussianRefJoint_channel, ``gaussianRefJoint_const] do
    let extra := (← Lean.collectAxioms decl).filter (· ∉ [``propext, ``Classical.choice, ``Quot.sound])
    unless extra.isEmpty do throwError "{decl} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
