import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.PolarReliabilityDecoder
import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.CapacityDecay

/-! Exact sign distributions of the normalized one-coordinate binary polar observations. -/

open MeasureTheory

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Conditional mean on the two aligned normalized likelihoods of a BSC label. -/
noncomputable def bscSignMean (x : OverlapLabel) (f : ℝ → ℝ) : ℝ :=
  (1 - crossover x) * f (overlapBias x) + crossover x * f (-overlapBias x)

theorem bscSignMean_minus (x y : OverlapLabel) (f : ℝ → ℝ) :
    bscSignMean x (fun a => bscSignMean y (fun b => f (a * b))) =
      bscSignMean (minusOverlapLabel (x, y)) f := by
  have hconv := crossover_minus (x, y)
  have hbias : overlapBias (minusOverlapLabel (x, y)) = overlapBias x * overlapBias y := by
    unfold crossover at hconv
    change (1 - overlapBias (minusOverlapLabel (x, y))) / 2 =
      (1 - (1 - overlapBias x) / 2) * ((1 - overlapBias y) / 2) +
        ((1 - overlapBias x) / 2) * (1 - (1 - overlapBias y) / 2) at hconv
    nlinarith only [hconv]
  simp only [bscSignMean, hconv, hbias, mul_neg, neg_mul, neg_neg]
  ring

private theorem normalizedSignMass {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (z : OverlapLabel)
    (hz : z.val = 2 * Real.sqrt (a * b) / (a + b)) (f : ℝ → ℝ) :
    a * f ((a - b) / (a + b)) + b * f (-((a - b) / (a + b))) = (a + b) * bscSignMean z f := by
  by_cases h : a + b = 0
  · have ha₀ : a = 0 := by linarith
    have hb₀ : b = 0 := by linarith
    simp [ha₀, hb₀]
  have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
  let d := (a - b) / (a + b)
  have hbias : overlapBias z = |d| := by
    apply (sq_eq_sq₀ (overlapBias_nonneg _) (abs_nonneg _)).mp
    rw [overlapBias_sq, sq_abs, hz, div_pow, mul_pow, Real.sq_sqrt (mul_nonneg ha hb)]
    dsimp [d]
    field_simp
    ring
  have hd : (a + b) * d = a - b := by dsimp [d]; field_simp
  change a * f d + b * f (-d) = _
  by_cases hab : b ≤ a
  · have hd0 : 0 ≤ d := div_nonneg (sub_nonneg.mpr hab) hs.le
    rw [abs_of_nonneg hd0] at hbias
    have h₀ : (a + b) * (1 - crossover z) = a := by
      unfold crossover
      rw [hbias]
      linarith only [hd]
    have h₁ : (a + b) * crossover z = b := by
      unfold crossover
      rw [hbias]
      linarith only [hd]
    rw [bscSignMean, hbias, mul_add, ← mul_assoc, ← mul_assoc, h₀, h₁]
  · have hd0 : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hab)) hs.le
    rw [abs_of_nonpos hd0] at hbias
    have h₀ : (a + b) * (1 - crossover z) = b := by
      unfold crossover
      rw [hbias]
      linarith only [hd]
    have h₁ : (a + b) * crossover z = a := by
      unfold crossover
      rw [hbias]
      linarith only [hd]
    rw [bscSignMean, hbias, mul_add, ← mul_assoc, ← mul_assoc, h₀, h₁, neg_neg, add_comm]

private theorem normalizePlus_neg_neg (a b : ℝ) : normalizePlus (-a) (-b) = -normalizePlus a b := by
  unfold normalizePlus
  rw [neg_mul_neg, ← neg_add, neg_div]

private theorem plusLikelihoods_difference (x y : OverlapLabel) (b : Bool) :
    ((plusLikelihoods (x, y) b).1 - (plusLikelihoods (x, y) b).2) /
      ((plusLikelihoods (x, y) b).1 + (plusLikelihoods (x, y) b).2) =
        normalizePlus (overlapBias x) (if b then overlapBias y else -overlapBias y) := by
  let u := overlapBias x
  let v := overlapBias y
  let p := (1 - u) / 2
  let q := (1 - v) / 2
  cases b
  · change ((1 - p) * q - p * (1 - q)) / ((1 - p) * q + p * (1 - q)) = normalizePlus u (-v)
    rw [show (1 - p) * q - p * (1 - q) = (u - v) / 2 by dsimp [p, q]; ring,
      show (1 - p) * q + p * (1 - q) = (1 - u * v) / 2 by dsimp [p, q]; ring,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    simp [normalizePlus, sub_eq_add_neg]
  · change ((1 - p) * (1 - q) - p * q) / ((1 - p) * (1 - q) + p * q) = normalizePlus u v
    rw [show (1 - p) * (1 - q) - p * q = (u + v) / 2 by dsimp [p, q]; ring,
      show (1 - p) * (1 - q) + p * q = (1 + u * v) / 2 by dsimp [p, q]; ring,
      div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
    rfl

/-- The plus observation's two parity branches have exactly their BSC mixture
weights. Equal likelihoods and zero-mass branches are included. -/
theorem bscSignMean_plus (x y : OverlapLabel) (f : ℝ → ℝ) :
    bscSignMean x (fun a => bscSignMean y (fun b => f (normalizePlus a b))) =
      ((plusLikelihoods (x, y) true).1 + (plusLikelihoods (x, y) true).2) *
        bscSignMean (plusOverlapLabel (x, y) true) f +
      ((plusLikelihoods (x, y) false).1 + (plusLikelihoods (x, y) false).2) *
        bscSignMean (plusOverlapLabel (x, y) false) f := by
  have hweight (b : Bool) := normalizedSignMass (plusLikelihoods_nonnegative (x, y) b).1
    (plusLikelihoods_nonnegative (x, y) b).2 (plusOverlapLabel (x, y) b)
    (plusOverlapLabel_eq_likelihood_overlap (x, y) b) f
  have htrue := hweight true
  have hfalse := hweight false
  rw [plusLikelihoods_difference] at htrue hfalse
  simp only [Bool.false_eq_true, ite_true, ite_false] at htrue hfalse
  rw [← htrue, ← hfalse]
  have hsign : normalizePlus (-overlapBias x) (overlapBias y) =
      -normalizePlus (overlapBias x) (-overlapBias y) := by
    simpa only [neg_neg] using normalizePlus_neg_neg (overlapBias x) (-overlapBias y)
  simp only [bscSignMean, crossover, plusLikelihoods, ite_true, Bool.false_eq_true,
    ite_false, normalizePlus_neg_neg, hsign]
  ring

theorem bscSignMean_measurable {f : ℝ → ℝ} (hf : Measurable f) : Measurable (fun x => bscSignMean x f) := by
  have hb : Measurable overlapBias := by unfold overlapBias; fun_prop
  have hc := crossover_continuous.measurable
  exact ((measurable_const.sub hc).mul (hf.comp hb)).add (hc.mul (hf.comp hb.neg))

theorem bscSignMean_abs_le {f : ℝ → ℝ} {C : ℝ} (hC : ∀ u, |f u| ≤ C) (x : OverlapLabel) :
    |bscSignMean x f| ≤ C := by
  have h := crossover_mem_half x
  have hp : 0 ≤ 1 - crossover x := by linarith [h.2]
  unfold bscSignMean
  calc
    _ ≤ |(1 - crossover x) * f (overlapBias x)| + |crossover x * f (-overlapBias x)| := abs_add_le _ _
    _ ≤ (1 - crossover x) * C + crossover x * C := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp, abs_of_nonneg h.1]
      exact add_le_add (mul_le_mul_of_nonneg_left (hC _) hp) (mul_le_mul_of_nonneg_left (hC _) h.1)
    _ = _ := by ring

/-- A decoder sign can be wrong only on a nonpositive aligned likelihood. The
probability of that event is bounded by the overlap, including zero ties. -/
theorem bscSignMean_nonpositive_le_overlap (x : OverlapLabel) :
    bscSignMean x (fun d => if d ≤ 0 then (1 : ℝ) else 0) ≤ x.val := by
  by_cases hz : overlapBias x = 0
  · have hval : x.val = 1 := by
      apply (sq_eq_sq₀ x.property.1 (by norm_num)).mp
      have h := overlapBias_sq x
      rw [hz] at h
      nlinarith only [h]
    simp [hval, bscSignMean, hz]
  · have hpos : 0 < overlapBias x := lt_of_le_of_ne (overlapBias_nonneg x) (Ne.symm hz)
    simp only [bscSignMean, ite_eq_right (not_le.mpr hpos), ite_eq_left (neg_nonpos.mpr hpos.le), mul_zero,
      mul_one, zero_add]
    have hcomp : 1 - x.val ≤ overlapBias x := by
      apply (sq_le_sq₀ (sub_nonneg.mpr x.property.2) hpos.le).mp
      rw [overlapBias_sq]
      nlinarith only [mul_nonneg x.property.1 (sub_nonneg.mpr x.property.2)]
    unfold crossover
    linarith [x.property.1]

theorem integral_bscSignMean_minus (μ : ProbabilityMeasure OverlapLabel) {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ x : OverlapLabel × OverlapLabel, bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => f (a * b)))
      ∂(μ.toMeasure.prod μ.toMeasure)) = ∫ z, bscSignMean z f ∂(minusOverlapMixture μ).toMeasure := by
  unfold minusOverlapMixture
  rw [ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_prod,
    integral_map minusOverlapLabel_measurable.aemeasurable (bscSignMean_measurable hf).aestronglyMeasurable]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => bscSignMean_minus x.1 x.2 f)

theorem integral_bscSignMean_plus (μ : ProbabilityMeasure OverlapLabel) {f : ℝ → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ d, |f d| ≤ C) :
    (∫ x : OverlapLabel × OverlapLabel, bscSignMean x.1 (fun a => bscSignMean x.2 (fun b => f (normalizePlus a b)))
      ∂(μ.toMeasure.prod μ.toMeasure)) = ∫ z, bscSignMean z f ∂(plusOverlapMixture μ).toMeasure := by
  have hint : Integrable (fun z => bscSignMean z f) (plusOverlapMixture μ).toMeasure :=
    Integrable.of_bound (bscSignMean_measurable hf).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using bscSignMean_abs_le hC z)
  rw [integral_plusOverlapMixture μ _ hint]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => bscSignMean_plus x.1 x.2 f)

theorem integral_bscSignMean_nonpositive_le_overlap (μ : ProbabilityMeasure OverlapLabel) :
    (∫ x, bscSignMean x (fun d => if d ≤ 0 then (1 : ℝ) else 0) ∂μ.toMeasure) ≤ mixtureOverlap μ := by
  let f := fun d : ℝ => if d ≤ 0 then (1 : ℝ) else 0
  have hf : Measurable f := Measurable.ite measurableSet_Iic measurable_const measurable_const
  have hC (d : ℝ) : |f d| ≤ 1 := by dsimp [f]; split <;> norm_num
  have hint : Integrable (fun z => bscSignMean z f) μ.toMeasure :=
    Integrable.of_bound (bscSignMean_measurable hf).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun z => by simpa [Real.norm_eq_abs] using bscSignMean_abs_le hC z)
  exact integral_mono hint (integrable_overlap id measurable_id) bscSignMean_nonpositive_le_overlap

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
