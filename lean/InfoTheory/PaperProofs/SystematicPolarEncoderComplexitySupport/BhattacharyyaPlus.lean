import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaMixture
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPath
import Mathlib.Data.Bool.Count
import Mathlib.Data.Fintype.Fin
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic.FieldSimp

/-! The plus transform and the two deterministic bounds along each polar path. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal unitInterval

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

private theorem bias_mul_le_one (x y : OverlapLabel) : overlapBias x * overlapBias y ≤ 1 := by
  simpa using mul_le_mul (overlapBias_le_one x) (overlapBias_le_one y) (overlapBias_nonneg y) zero_le_one

/-- Under equal input priors the two BSC noise bits agree with this probability. -/
private noncomputable def agreeWeight (x : OverlapLabel × OverlapLabel) : I :=
  ⟨(1 + overlapBias x.1 * overlapBias x.2) / 2, by
    constructor
    · have := mul_nonneg (overlapBias_nonneg x.1) (overlapBias_nonneg x.2)
      linarith
    · linarith [bias_mul_le_one x.1 x.2]⟩

/-- The mass preceding normalization of the agreement and disagreement outcomes. -/
private noncomputable def agreementMass (x y : OverlapLabel) (agree : Bool) : ℝ :=
  if agree then 1 + overlapBias x * overlapBias y else 1 - overlapBias x * overlapBias y

private theorem overlap_le_agreementMass (x y : OverlapLabel) (agree : Bool) :
    x.val * y.val ≤ agreementMass x y agree := by
  have hxy : 0 ≤ x.val * y.val := mul_nonneg x.2.1 y.2.1
  have hpos : 0 ≤ 1 - overlapBias x * overlapBias y := sub_nonneg.mpr (bias_mul_le_one x y)
  have hb := mul_nonneg (overlapBias_nonneg x) (overlapBias_nonneg y)
  have hsq : (x.val * y.val) ^ 2 ≤ (1 - overlapBias x * overlapBias y) ^ 2 := by
    have h : (1 - overlapBias x * overlapBias y) ^ 2 - (x.val * y.val) ^ 2 = (overlapBias x - overlapBias y) ^ 2 := by
      rw [mul_pow, show x.val ^ 2 = 1 - overlapBias x ^ 2 by rw [overlapBias_sq]; ring,
        show y.val ^ 2 = 1 - overlapBias y ^ 2 by rw [overlapBias_sq]; ring]
      ring
    linarith [sq_nonneg (overlapBias x - overlapBias y)]
  have h := (sq_le_sq₀ hxy hpos).mp hsq
  cases agree
  · exact h
  · simp only [agreementMass, ite_true]
    linarith

/-- Bhattacharyya overlap of either plus branch, with zero used on zero-mass branches.
The numerator is the unnormalized pair overlap, and the denominator is twice the
conditional mass of the branch. -/
noncomputable def plusOverlapLabel (x : OverlapLabel × OverlapLabel) (agree : Bool) :
    OverlapLabel :=
  ⟨x.1.val * x.2.val / agreementMass x.1 x.2 agree, by
    have hxy : 0 ≤ x.1.val * x.2.val := mul_nonneg x.1.2.1 x.2.2.1
    have h := overlap_le_agreementMass x.1 x.2 agree
    exact ⟨div_nonneg hxy (hxy.trans h), div_le_one_of_le₀ h (hxy.trans h)⟩⟩

private theorem mass_mul_plusOverlapLabel (x : OverlapLabel × OverlapLabel) (b : Bool) :
    agreementMass x.1 x.2 b * (plusOverlapLabel x b).val = x.1.val * x.2.val := by
  change agreementMass x.1 x.2 b * (x.1.val * x.2.val / agreementMass x.1 x.2 b) = _
  by_cases h : agreementMass x.1 x.2 b = 0
  · have hxy : x.1.val * x.2.val = 0 :=
      le_antisymm (h ▸ overlap_le_agreementMass x.1 x.2 b) (mul_nonneg x.1.2.1 x.2.2.1)
    simp [h, hxy]
  · field_simp

/-- The two channel-output likelihoods for a fixed parity of the two BSC noises.
The first observation equals the input under the first likelihood, and differs
from the input under the second likelihood. -/
noncomputable def plusLikelihoods (x : OverlapLabel × OverlapLabel) (b : Bool) : ℝ × ℝ :=
  let p := (1 - overlapBias x.1) / 2
  let q := (1 - overlapBias x.2) / 2
  if b then ((1 - p) * (1 - q), p * q) else ((1 - p) * q, p * (1 - q))

theorem plusLikelihoods_nonnegative (x : OverlapLabel × OverlapLabel) (b : Bool) :
    0 ≤ (plusLikelihoods x b).1 ∧ 0 ≤ (plusLikelihoods x b).2 := by
  have hp : 0 ≤ (1 - overlapBias x.1) / 2 := by linarith [overlapBias_le_one x.1]
  have hq : 0 ≤ (1 - overlapBias x.2) / 2 := by linarith [overlapBias_le_one x.2]
  have hp' : 0 ≤ 1 - (1 - overlapBias x.1) / 2 := by linarith [overlapBias_nonneg x.1]
  have hq' : 0 ≤ 1 - (1 - overlapBias x.2) / 2 := by linarith [overlapBias_nonneg x.2]
  cases b
  · exact ⟨mul_nonneg hp' hq, mul_nonneg hp hq'⟩
  · exact ⟨mul_nonneg hp' hq', mul_nonneg hp hq⟩

private theorem plusLikelihoods_sum (x : OverlapLabel × OverlapLabel) (b : Bool) :
    (plusLikelihoods x b).1 + (plusLikelihoods x b).2 = agreementMass x.1 x.2 b / 2 := by
  cases b <;> simp [plusLikelihoods, agreementMass] <;> ring

theorem plusLikelihoods_branch_probability (x : OverlapLabel × OverlapLabel) :
    (plusLikelihoods x true).1 + (plusLikelihoods x true).2 = (agreeWeight x : ℝ) ∧
    (plusLikelihoods x false).1 + (plusLikelihoods x false).2 = 1 - (agreeWeight x : ℝ) := by
  constructor <;> rw [plusLikelihoods_sum]
  · rfl
  · simp [agreementMass, agreeWeight]
    ring

/-- The plus mixture really uses the Bhattacharyya overlap of the conditional
binary channel on the selected parity branch. -/
theorem plusOverlapLabel_eq_likelihood_overlap (x : OverlapLabel × OverlapLabel) (b : Bool) :
    (plusOverlapLabel x b).val =
      2 * Real.sqrt ((plusLikelihoods x b).1 * (plusLikelihoods x b).2) /
        ((plusLikelihoods x b).1 + (plusLikelihoods x b).2) := by
  obtain ⟨h₁,h₂⟩ := plusLikelihoods_nonnegative x b
  have hxy := mul_nonneg x.1.2.1 x.2.2.1
  have hprod : 16 * ((plusLikelihoods x b).1 * (plusLikelihoods x b).2) =
      (x.1.val * x.2.val) ^ 2 := by
    rw [mul_pow, show x.1.val ^ 2 = 1 - overlapBias x.1 ^ 2 by rw [overlapBias_sq]; ring,
      show x.2.val ^ 2 = 1 - overlapBias x.2 ^ 2 by rw [overlapBias_sq]; ring]
    cases b <;> simp [plusLikelihoods] <;> ring
  have hn : 2 * Real.sqrt ((plusLikelihoods x b).1 * (plusLikelihoods x b).2) =
      x.1.val * x.2.val / 2 := by
    apply (sq_eq_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (div_nonneg hxy (by norm_num))).mp
    rw [mul_pow, Real.sq_sqrt (mul_nonneg h₁ h₂), div_pow]
    linarith
  rw [hn, plusLikelihoods_sum]
  change x.1.val * x.2.val / agreementMass x.1 x.2 b =
    x.1.val * x.2.val / 2 / (agreementMass x.1 x.2 b / 2)
  by_cases h : agreementMass x.1 x.2 b = 0
  · simp [h]
  · field_simp

private theorem measurable_plusOverlapLabel (b : Bool) :
    Measurable (plusOverlapLabel · b) := by
  apply Measurable.subtype_mk
  cases b <;> simp only [agreementMass, Bool.false_eq_true, ↓reduceIte, overlapBias] <;> fun_prop

private theorem measurable_agreeWeight : Measurable agreeWeight := by
  apply Measurable.subtype_mk
  change Measurable (fun x : OverlapLabel × OverlapLabel =>
    (1 + overlapBias x.1 * overlapBias x.2) / 2)
  unfold overlapBias
  fun_prop

private noncomputable def plusOverlapKernel : Kernel (OverlapLabel × OverlapLabel) OverlapLabel where
  toFun x := bernoulliMeasure (plusOverlapLabel x true) (plusOverlapLabel x false) (agreeWeight x)
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    classical
    simp only [bernoulliMeasure_apply _ hs]
    have htrue := measurable_plusOverlapLabel true hs
    have hfalse := measurable_plusOverlapLabel false hs
    have hweight :
        Measurable (fun x => (unitInterval.toNNReal (agreeWeight x) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp
        (unitInterval.toNNReal_continuous.measurable.comp measurable_agreeWeight)
    have hcompl :
        Measurable (fun x => (unitInterval.toNNReal (σ (agreeWeight x)) : ℝ≥0∞)) :=
      measurable_coe_nnreal_ennreal.comp
        (unitInterval.toNNReal_continuous.measurable.comp
          (unitInterval.continuous_symm.measurable.comp measurable_agreeWeight))
    exact Measurable.ite htrue (Measurable.ite hfalse measurable_const hweight)
      (Measurable.ite hfalse hcompl measurable_const)

private instance : IsMarkovKernel plusOverlapKernel := by
  refine ⟨fun x => ?_⟩
  change IsProbabilityMeasure
    (bernoulliMeasure (plusOverlapLabel x true) (plusOverlapLabel x false) (agreeWeight x))
  infer_instance

private noncomputable def drawPair (μ : ProbabilityMeasure OverlapLabel) :
    Kernel Unit (OverlapLabel × OverlapLabel) :=
  Kernel.const Unit (μ.toMeasure.prod μ.toMeasure)

private instance (μ : ProbabilityMeasure OverlapLabel) : IsMarkovKernel (drawPair μ) := by
  unfold drawPair
  infer_instance

/-- The BSC mixture law for plus: keep both independently drawn labels and
condition their combined BSC on whether the observations agree. -/
noncomputable def plusOverlapMixture (μ : ProbabilityMeasure OverlapLabel) :
    ProbabilityMeasure OverlapLabel :=
  ⟨(plusOverlapKernel ∘ₖ drawPair μ) (), inferInstance⟩

theorem integral_plusOverlapMixture (μ : ProbabilityMeasure OverlapLabel)
    (f : OverlapLabel → ℝ) (hf : Integrable f (plusOverlapMixture μ).toMeasure) :
    (∫ y, f y ∂(plusOverlapMixture μ).toMeasure) =
      ∫ x : OverlapLabel × OverlapLabel,
        ((plusLikelihoods x true).1 + (plusLikelihoods x true).2) * f (plusOverlapLabel x true) +
        ((plusLikelihoods x false).1 + (plusLikelihoods x false).2) * f (plusOverlapLabel x false)
        ∂(μ.toMeasure.prod μ.toMeasure) := by
  change (∫ y, f y ∂(plusOverlapKernel ∘ₖ drawPair μ) ()) = _
  rw [Kernel.integral_comp hf]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  change (∫ y, f y ∂bernoulliMeasure (plusOverlapLabel x true)
    (plusOverlapLabel x false) (agreeWeight x)) = _
  obtain ⟨htrue,hfalse⟩ := plusLikelihoods_branch_probability x
  simp only [integral_bernoulliMeasure, smul_eq_mul, htrue, hfalse]

theorem mixtureOverlap_plus_sq (μ : ProbabilityMeasure OverlapLabel) :
    mixtureOverlap (plusOverlapMixture μ) = mixtureOverlap μ ^ 2 := by
  change ∫ x : OverlapLabel, x.val ∂(plusOverlapKernel ∘ₖ drawPair μ) () = _
  rw [Kernel.integral_comp (Integrable.of_bound measurable_subtype_coe.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x : OverlapLabel => by
      rw [Real.norm_eq_abs, abs_of_nonneg x.2.1]; exact x.2.2))]
  have hs (x : OverlapLabel × OverlapLabel) :
      (∫ y : OverlapLabel, y.val ∂plusOverlapKernel x) = x.1.val * x.2.val := by
    change (∫ y : OverlapLabel, y.val ∂bernoulliMeasure (plusOverlapLabel x true)
      (plusOverlapLabel x false) (agreeWeight x)) = _
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul]
    have hp : (agreeWeight x : ℝ) = agreementMass x.1 x.2 true / 2 := rfl
    have hn : 1 - (agreeWeight x : ℝ) = agreementMass x.1 x.2 false / 2 := by
      simp [agreeWeight, agreementMass]
      ring
    rw [hn, hp]
    linarith [mass_mul_plusOverlapLabel x true, mass_mul_plusOverlapLabel x false]
  simp_rw [hs]
  change (∫ x : OverlapLabel × OverlapLabel, x.1.val * x.2.val
    ∂μ.toMeasure.prod μ.toMeasure) = _
  rw [integral_prod_mul, pow_two]
  rfl

theorem bms_mixture_bhattacharyya_path (μ : ProbabilityMeasure OverlapLabel) (w : List Bool) :
    mixtureOverlap μ ^ (2 ^ w.count true) ≤
      mixtureOverlap (syntheticPrefix minusOverlapMixture plusOverlapMixture μ w) ∧
    (1 - mixtureOverlap μ) ^ (2 ^ w.count false) ≤
      1 - mixtureOverlap (syntheticPrefix minusOverlapMixture plusOverlapMixture μ w) :=
  bhattacharyya_path_bounds _ _ _ (fun U => ⟨mixtureOverlap_nonneg U, mixtureOverlap_le_one U⟩)
    mixtureOverlap_plus_sq mixtureOverlap_le_minus (fun U => (mixtureOverlap_minus_bounds U).2) μ w

/-- Lemma 1's pathwise inequalities, indexed by a length-j Boolean word. -/
theorem bms_bhattacharyya_pathwise (μ : ProbabilityMeasure OverlapLabel) (j : ℕ)
    (w : Fin j → Bool) :
    let weight := (Finset.univ.filter fun i => w i = true).card
    let Ww := syntheticPrefix minusOverlapMixture plusOverlapMixture μ (List.ofFn w)
    mixtureOverlap μ ^ (2 ^ weight) ≤ mixtureOverlap Ww ∧
      (1 - mixtureOverlap μ) ^ (2 ^ (j - weight)) ≤ 1 - mixtureOverlap Ww := by
  have hlen := List.count_false_add_count_true (List.ofFn w)
  simp only [List.length_ofFn] at hlen
  have hfalse : (List.ofFn w).count false = j - (List.ofFn w).count true := by omega
  have h := bms_mixture_bhattacharyya_path μ (List.ofFn w)
  simp only [hfalse, List.count_ofFn] at h
  exact h

/-- Lemma 1, using the independent BSC mixture representation of a BMS channel. -/
theorem deterministicBmsBhattacharyyaBounds (μ : ProbabilityMeasure OverlapLabel) :
    (Real.sqrt 2 * mixtureOverlap μ * (1 - mixtureOverlap μ) ≤
      mixtureOverlap (minusOverlapMixture μ) ∧
    mixtureOverlap (minusOverlapMixture μ) ≤ 2 * mixtureOverlap μ - mixtureOverlap μ ^ 2) ∧
    ∀ (j : ℕ) (w : Fin j → Bool),
      let weight := (Finset.univ.filter fun i => w i = true).card
      let Ww := syntheticPrefix minusOverlapMixture plusOverlapMixture μ (List.ofFn w)
      mixtureOverlap μ ^ (2 ^ weight) ≤ mixtureOverlap Ww ∧
        (1 - mixtureOverlap μ) ^ (2 ^ (j - weight)) ≤ 1 - mixtureOverlap Ww :=
  ⟨mixtureOverlap_minus_bounds μ, bms_bhattacharyya_pathwise μ⟩

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
