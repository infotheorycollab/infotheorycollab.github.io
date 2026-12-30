import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.BhattacharyyaPlus
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.WalshEndpoint
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.ChannelDegradation
import InfoTheory.Solutions.PolarCodeScalingExponentSupport.Conservation
import InfoTheory.Solutions.RelayChannelSupport.ChongMotaniInequalities
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The quadratic bound on the symmetric capacity of the minus channel. -/

open MeasureTheory
open InfoTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

noncomputable def crossover (x : OverlapLabel) : ℝ :=
  (1 - overlapBias x) / 2

theorem crossover_mem_half (x : OverlapLabel) : crossover x ∈ Set.Icc (0 : ℝ) (1/2) := by
  constructor <;> unfold crossover
  · linarith [overlapBias_le_one x]
  · linarith [overlapBias_nonneg x]

theorem crossover_continuous : Continuous crossover := by
  unfold crossover overlapBias
  fun_prop

private theorem crossover_mem (x : OverlapLabel) : crossover x ∈ Set.Icc (0 : ℝ) 1 := by
  constructor <;> unfold crossover
  · linarith [overlapBias_le_one x]
  · linarith [overlapBias_nonneg x]

/-- Uniform-input capacity in bits for a BSC mixture label. -/
noncomputable def componentCapacity (x : OverlapLabel) : ℝ :=
  1 - binaryEntropy (crossover x)

private theorem componentCapacity_mem (x : OverlapLabel) : componentCapacity x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Known.binaryEntropy_le_one (crossover_mem x).1 (crossover_mem x).2),
    sub_le_self _ (Known.binaryEntropy_nonneg (crossover_mem x).1 (crossover_mem x).2)⟩

private theorem componentCapacity_measurable : Measurable componentCapacity := by
  have hp : Continuous crossover := by unfold crossover overlapBias; fun_prop
  have hbin : Continuous (fun x : OverlapLabel => binaryEntropy (crossover x)) :=
    continuousOn_univ.mp
      (Solutions.RelayChannelSupport.ChongMotani.continuousOn_binaryEntropy.comp hp.continuousOn (fun x _ => crossover_mem x))
  exact (continuous_const.sub hbin).measurable

private theorem componentCapacity_integrable {σ : Type*} [MeasurableSpace σ] {μ : Measure σ}
    [IsFiniteMeasure μ] (f : σ → OverlapLabel) (hf : Measurable f) :
    Integrable (fun x => componentCapacity (f x)) μ :=
  integrable_overlap (fun x => ⟨componentCapacity (f x), componentCapacity_mem _⟩)
    ((componentCapacity_measurable.comp hf).subtype_mk)

theorem componentCapacity_le_squared_bias (x : OverlapLabel) :
    componentCapacity x ≤ overlapBias x ^ 2 := by
  have h := Solutions.RelayChannelSupport.ChongMotani.four_mul_le_binaryEntropy
    (crossover_mem x).1 (crossover_mem x).2
  unfold componentCapacity
  unfold crossover at h ⊢
  nlinarith

theorem squared_bias_le_componentCapacity (x : OverlapLabel) :
    overlapBias x ^ 2 ≤ 2 * Real.log 2 * componentCapacity x := by
  let p := crossover x
  let P := ProbDist.bernoulli p (crossover_mem x).1 (crossover_mem x).2
  let f : Bool → ZMod 2 := fun b => if b then 1 else 0
  have hinj : Function.Injective f := by
    intro a b h
    cases a <;> cases b <;> simp_all [f]
  have hzero : (P.map f).pmf 0 = 1 - p := by simp [P, f, ProbDist.map, ProbDist.bernoulli]
  have hone : (P.map f).pmf 1 = p := by simp [P, f, ProbDist.map, ProbDist.bernoulli]
  have hbij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, by simp⟩
  have hEntropy : shannonEntropy (P.map f) = shannonEntropy P :=
    Bridge.shannonEntropy_map_equiv (Equiv.ofBijective f hbij) P
  have h := Solutions.PolarCodeScalingExponent.binary_squared_bias_le_deficit (P.map f)
  rw [hzero, hone, hEntropy, Known.shannonEntropy_bernoulli] at h
  rw [show p = (1 - overlapBias x) / 2 from rfl] at h
  unfold componentCapacity crossover
  convert h using 1
  ring

/-- The symmetric capacity of a BMS channel in its BSC mixture representation. -/
noncomputable def mixtureCapacity (μ : ProbabilityMeasure OverlapLabel) : ℝ :=
  ∫ x, componentCapacity x ∂μ.toMeasure

theorem mixtureCapacity_nonneg (μ : ProbabilityMeasure OverlapLabel) : 0 ≤ mixtureCapacity μ :=
  integral_nonneg fun x => (componentCapacity_mem x).1

private theorem minus_squared_bias (x : OverlapLabel × OverlapLabel) :
    overlapBias (minusOverlapLabel x) ^ 2 = overlapBias x.1 ^ 2 * overlapBias x.2 ^ 2 := by
  rw [overlapBias_sq, overlapBias_sq, overlapBias_sq]
  change 1 - minusBscOverlap x.1 x.2 ^ 2 = _
  unfold minusBscOverlap
  have hnon : 0 ≤ 1 - x.1.val ^ 2 := by
    nlinarith [mul_nonneg x.1.2.1 (sub_nonneg.mpr x.1.2.2)]
  rw [Real.sq_sqrt (by nlinarith [sq_nonneg x.1.val, mul_nonneg (sq_nonneg x.2.val) hnon])]
  ring

/-- The crossover probability of the minus BSC is the parity of its two noises. -/
theorem crossover_minus (x : OverlapLabel × OverlapLabel) :
    crossover (minusOverlapLabel x) = (1 - crossover x.1) * crossover x.2 +
      crossover x.1 * (1 - crossover x.2) := by
  have h := (sq_eq_sq₀ (overlapBias_nonneg _) (mul_nonneg
    (overlapBias_nonneg x.1) (overlapBias_nonneg x.2))).mp
    (by rw [mul_pow, minus_squared_bias])
  unfold crossover
  rw [h]
  ring

/-- Recover the posterior entropy from the normalized binary-channel overlap,
including an observation whose total probability vanishes. -/
theorem weighted_component_entropy_eq_posterior (x : OverlapLabel) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x.val = 2 * Real.sqrt (a*b) / (a+b)) :
    (a+b) * (1 - componentCapacity x) =
      Solutions.PolarCodeScalingExponent.posteriorCellEntropy a b := by
  let s := a+b
  by_cases hs : s = 0
  · have hzero : a + b = 0 := hs
    have haz : a = 0 := by linarith
    have hbz : b = 0 := by linarith
    simp [haz, hbz, Solutions.PolarCodeScalingExponent.posteriorCellEntropy]
  have hs' : 0 < s := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hs)
  have hsq : overlapBias x ^ 2 = (|a-b| / s) ^ 2 := by
    rw [overlapBias_sq, hx, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hb), div_pow, sq_abs]
    change 1 - 2 ^ 2 * (a*b) / s ^ 2 = (a-b) ^ 2 / s ^ 2
    field_simp
    dsimp [s]
    ring
  have hbias := (sq_eq_sq₀ (overlapBias_nonneg x) (div_nonneg (abs_nonneg _) hs'.le)).mp hsq
  have hcross : crossover x = min a b / s := by
    rw [crossover, hbias]
    rcases le_total a b with hab | hba
    · rw [abs_of_nonpos (sub_nonpos.mpr hab), min_eq_left hab]
      field_simp
      dsimp [s]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hba), min_eq_right hba]
      field_simp
      dsimp [s]
      ring
  unfold componentCapacity Solutions.PolarCodeScalingExponent.posteriorCellEntropy
  rw [hcross]
  ring

theorem mixtureCapacity_minus_integral (μ : ProbabilityMeasure OverlapLabel) :
    mixtureCapacity (minusOverlapMixture μ) =
      ∫ x : OverlapLabel × OverlapLabel, componentCapacity (minusOverlapLabel x)
        ∂(μ.toMeasure.prod μ.toMeasure) := by
  unfold mixtureCapacity minusOverlapMixture
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    integral_map minusOverlapLabel_measurable.aemeasurable componentCapacity_measurable.aestronglyMeasurable]

theorem mixtureCapacity_minus_quadratic (μ : ProbabilityMeasure OverlapLabel) :
    mixtureCapacity (minusOverlapMixture μ) ≤ (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 := by
  let ν := μ.toMeasure.prod μ.toMeasure
  have hs : Measurable (fun x : OverlapLabel => overlapBias x ^ 2) := by
    unfold overlapBias
    fun_prop
  have hf : Integrable (fun x : OverlapLabel => overlapBias x ^ 2) μ.toMeasure := by
    apply Integrable.of_bound hs.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), overlapBias_sq]
      nlinarith
  have hval := componentCapacity_integrable id (μ := μ.toMeasure) measurable_id
  have hlog : 0 ≤ 2 * Real.log 2 := by positivity
  have hmean :
      (∫ x : OverlapLabel, overlapBias x ^ 2 ∂μ.toMeasure) ≤
        (2 * Real.log 2) * mixtureCapacity μ := by
    unfold mixtureCapacity
    rw [← integral_const_mul]
    exact integral_mono hf (hval.const_mul _) squared_bias_le_componentCapacity
  rw [mixtureCapacity_minus_integral]
  calc
    _ ≤ ∫ x : OverlapLabel × OverlapLabel, overlapBias x.1 ^ 2 * overlapBias x.2 ^ 2 ∂ν :=
      integral_mono (componentCapacity_integrable _ minusOverlapLabel_measurable)
        (hf.mul_prod hf) (fun x => (componentCapacity_le_squared_bias (minusOverlapLabel x)).trans_eq
          (minus_squared_bias x))
    _ = (∫ x : OverlapLabel, overlapBias x ^ 2 ∂μ.toMeasure) ^ 2 := by
      change (∫ x : OverlapLabel × OverlapLabel, overlapBias x.1 ^ 2 * overlapBias x.2 ^ 2
        ∂μ.toMeasure.prod μ.toMeasure) = _
      exact (integral_prod_mul (μ := μ.toMeasure) (ν := μ.toMeasure)
        (fun x => overlapBias x ^ 2) (fun x => overlapBias x ^ 2)).trans (pow_two _).symm
    _ ≤ (2 * Real.log 2) ^ 2 * (∫ x, componentCapacity x ∂μ.toMeasure) ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (integral_nonneg fun x => sq_nonneg (overlapBias x)) hmean 2

theorem mixtureCapacity_quadratic_coefficient (μ : ProbabilityMeasure OverlapLabel) :
    (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 ≤ 2 * mixtureCapacity μ ^ 2 ∧
      (0 < mixtureCapacity μ →
        (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 < 2 * mixtureCapacity μ ^ 2) := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hb := mul_nonneg hlog (sub_nonneg.mpr Real.log_two_lt_d9.le)
  have hc : (2 * Real.log 2) ^ 2 < 2 := by nlinarith only [Real.log_two_lt_d9, hb]
  exact ⟨mul_le_mul_of_nonneg_right hc.le (sq_nonneg _),
    fun h => mul_lt_mul_of_pos_right hc (sq_pos_of_pos h)⟩

/-- The entropy chain rule on the parity of two independent BSC noise bits.
The two posterior entropy terms include their branch probabilities. -/
theorem bsc_parity_entropy_identity {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    binaryEntropy ((1-p)*q + p*(1-q)) +
        Solutions.PolarCodeScalingExponent.posteriorCellEntropy ((1-p)*(1-q)) (p*q) +
        Solutions.PolarCodeScalingExponent.posteriorCellEntropy ((1-p)*q) (p*(1-q)) =
      binaryEntropy p + binaryEntropy q := by
  have hp' := sub_nonneg.mpr hp.2
  have hq' := sub_nonneg.mpr hq.2
  have hparity : 1 - ((1-p)*q + p*(1-q)) = (1-p)*(1-q) + p*q := by ring
  rw [Solutions.PolarCodeScalingExponent.posteriorCellEntropy_chain
    (mul_nonneg hp' hq') (mul_nonneg hp.1 hq.1),
    Solutions.PolarCodeScalingExponent.posteriorCellEntropy_chain
      (mul_nonneg hp' hq.1) (mul_nonneg hp.1 hq')]
  simp only [binaryEntropy]
  rw [hparity, Bridge.negPLogP_mul hp' hq', Bridge.negPLogP_mul hp.1 hq.1,
    Bridge.negPLogP_mul hp' hq.1, Bridge.negPLogP_mul hp.1 hq']
  ring

/-- Uniform-input capacity of the plus BSC pair with both reliability labels known.
The two posterior entropy contributions are weighted by the observed noise parity. -/
noncomputable def componentPlusCapacity (x : OverlapLabel × OverlapLabel) : ℝ :=
  1 - (Solutions.PolarCodeScalingExponent.posteriorCellEntropy
        (plusLikelihoods x true).1 (plusLikelihoods x true).2 +
      Solutions.PolarCodeScalingExponent.posteriorCellEntropy
        (plusLikelihoods x false).1 (plusLikelihoods x false).2)

theorem componentCapacity_child_sum (x : OverlapLabel × OverlapLabel) :
    componentCapacity (minusOverlapLabel x) + componentPlusCapacity x =
      componentCapacity x.1 + componentCapacity x.2 := by
  have h := bsc_parity_entropy_identity (crossover_mem x.1) (crossover_mem x.2)
  unfold componentCapacity componentPlusCapacity
  rw [crossover_minus]
  change (1 - binaryEntropy ((1 - crossover x.1) * crossover x.2 +
      crossover x.1 * (1 - crossover x.2))) +
      (1 - (Solutions.PolarCodeScalingExponent.posteriorCellEntropy
        ((1 - crossover x.1) * (1 - crossover x.2)) (crossover x.1 * crossover x.2) +
        Solutions.PolarCodeScalingExponent.posteriorCellEntropy
          ((1 - crossover x.1) * crossover x.2) (crossover x.1 * (1 - crossover x.2)))) = _
  linarith only [h]

/-- The symmetric capacity of the plus transform. Sampling the two reliability
labels first leaves the independently weighted posterior entropies of
their two noise-parity branches. -/
noncomputable def plusMixtureCapacity (μ : ProbabilityMeasure OverlapLabel) : ℝ :=
  ∫ x : OverlapLabel × OverlapLabel, componentPlusCapacity x ∂(μ.toMeasure.prod μ.toMeasure)

theorem plusMixtureCapacity_eq (μ : ProbabilityMeasure OverlapLabel) :
    plusMixtureCapacity μ = mixtureCapacity (plusOverlapMixture μ) := by
  unfold plusMixtureCapacity mixtureCapacity
  rw [integral_plusOverlapMixture μ componentCapacity
    (componentCapacity_integrable id measurable_id)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨ht₁,ht₂⟩ := plusLikelihoods_nonnegative x true
  obtain ⟨hf₁,hf₂⟩ := plusLikelihoods_nonnegative x false
  have ht := weighted_component_entropy_eq_posterior (plusOverlapLabel x true)
    ht₁ ht₂ (plusOverlapLabel_eq_likelihood_overlap x true)
  have hf := weighted_component_entropy_eq_posterior (plusOverlapLabel x false)
    hf₁ hf₂ (plusOverlapLabel_eq_likelihood_overlap x false)
  obtain ⟨hwt,hwf⟩ := plusLikelihoods_branch_probability x
  unfold componentPlusCapacity
  linarith only [ht, hf, hwt, hwf]

theorem mixtureCapacity_child_conservation (μ : ProbabilityMeasure OverlapLabel) :
    mixtureCapacity (minusOverlapMixture μ) + plusMixtureCapacity μ = 2 * mixtureCapacity μ := by
  let ν := μ.toMeasure.prod μ.toMeasure
  have hleft := componentCapacity_integrable Prod.fst (μ := ν) measurable_fst
  have hright := componentCapacity_integrable Prod.snd (μ := ν) measurable_snd
  have hminus := componentCapacity_integrable minusOverlapLabel (μ := ν) minusOverlapLabel_measurable
  have hplus : Integrable componentPlusCapacity ν := by
    have he (x : OverlapLabel × OverlapLabel) :
        componentPlusCapacity x =
          (componentCapacity x.1 + componentCapacity x.2) - componentCapacity (minusOverlapLabel x) :=
      by linarith only [componentCapacity_child_sum x]
    have hi := (hleft.add hright).sub hminus
    change Integrable (fun x => componentCapacity x.1 + componentCapacity x.2 -
      componentCapacity (minusOverlapLabel x)) ν at hi
    exact hi.congr (Filter.Eventually.of_forall fun x => (he x).symm)
  unfold plusMixtureCapacity mixtureCapacity
  change (mixtureCapacity (minusOverlapMixture μ)) + (∫ x, componentPlusCapacity x ∂ν) =
    2 * ∫ x, componentCapacity x ∂μ.toMeasure
  rw [mixtureCapacity_minus_integral, ← integral_add hminus hplus]
  simp_rw [componentCapacity_child_sum]
  rw [integral_add hleft hright, integral_fun_fst, integral_fun_snd]
  simp [two_mul]

theorem plusMixtureCapacity_nonneg (μ : ProbabilityMeasure OverlapLabel) :
    0 ≤ plusMixtureCapacity μ := by
  apply integral_nonneg
  intro x
  obtain ⟨hTa,hTb⟩ := plusLikelihoods_nonnegative x true
  obtain ⟨hFa,hFb⟩ := plusLikelihoods_nonnegative x false
  have hT := (Solutions.PolarCodeScalingExponent.posteriorCellEntropy_nonneg_le_mass hTa hTb).2
  have hF := (Solutions.PolarCodeScalingExponent.posteriorCellEntropy_nonneg_le_mass hFa hFb).2
  obtain ⟨hwt,hwf⟩ := plusLikelihoods_branch_probability x
  change 0 ≤ componentPlusCapacity x
  unfold componentPlusCapacity
  linarith only [hT, hF, hwt, hwf]

theorem zero_mixtureCapacity_children (μ : ProbabilityMeasure OverlapLabel)
    (hμ : mixtureCapacity μ = 0) :
    mixtureCapacity (minusOverlapMixture μ) = 0 ∧ plusMixtureCapacity μ = 0 := by
  have hsum := mixtureCapacity_child_conservation μ
  have hminus := mixtureCapacity_nonneg (minusOverlapMixture μ)
  have hplus := plusMixtureCapacity_nonneg μ
  constructor <;> linarith only [hsum, hminus, hplus, hμ]

theorem zero_mixtureOverlap_children (μ : ProbabilityMeasure OverlapLabel)
    (hμ : mixtureOverlap μ = 0) :
    mixtureOverlap (minusOverlapMixture μ) = 0 ∧ mixtureOverlap (plusOverlapMixture μ) = 0 := by
  have hminus := (mixtureOverlap_minus_bounds μ).2
  have hnonneg := mixtureOverlap_nonneg (minusOverlapMixture μ)
  constructor
  · simp [hμ] at hminus
    exact le_antisymm hminus hnonneg
  · simp [mixtureOverlap_plus_sq, hμ]

/-- Lemma A.1, including the strictness condition at positive capacity. -/
theorem bms_quadratic_capacity_decay (μ : ProbabilityMeasure OverlapLabel) :
    mixtureCapacity (plusOverlapMixture μ) ≤ 2 * mixtureCapacity μ ∧
    mixtureCapacity (minusOverlapMixture μ) ≤ (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 ∧
    (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 ≤ 2 * mixtureCapacity μ ^ 2 ∧
    (0 < mixtureCapacity μ →
      (2 * Real.log 2) ^ 2 * mixtureCapacity μ ^ 2 < 2 * mixtureCapacity μ ^ 2) := by
  refine ⟨?_, mixtureCapacity_minus_quadratic μ, mixtureCapacity_quadratic_coefficient μ⟩
  rw [← plusMixtureCapacity_eq]
  linarith only [mixtureCapacity_child_conservation μ, mixtureCapacity_nonneg (minusOverlapMixture μ)]

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
