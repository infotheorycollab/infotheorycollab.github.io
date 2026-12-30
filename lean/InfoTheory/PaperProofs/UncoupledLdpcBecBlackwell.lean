import InfoTheory.PaperProofs.UncoupledLdpcBecStability
import InfoTheory.PaperProofs.UncoupledLdpcBpCapacitySupport.BmsLikelihood

open MeasureTheory Set
open scoped ENNReal
namespace InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

universe u
variable {Y Z : Type u} [MeasurableSpace Y] [MeasurableSpace Z]

/-- Equality of the second and fourth posterior moments forces erasure support. -/
theorem erasure_support (a : BinaryObservation Y) (ha : a.moment 1 = a.moment 2) :
    ∀ᵐ y ∂a.outputLaw, a.posteriorMean y = 0 ∨ a.posteriorMean y = 1 ∨
      a.posteriorMean y = -1 := by
  have hn : ∀ᵐ y ∂a.outputLaw, 0 ≤ a.reliability y ^ 2 - a.reliability y ^ 4 := by
    filter_upwards [a.reliability_unit] with y hy
    exact sub_nonneg.mpr (pow_le_pow_of_le_one hy.1 hy.2 (by norm_num))
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn
    ((a.integrable_reliability_pow 2).sub (a.integrable_reliability_pow 4))).mp
    (by rw [integral_sub (a.integrable_reliability_pow 2) (a.integrable_reliability_pow 4)]
        exact sub_eq_zero.mpr ha)
  filter_upwards [hz] with y hy
  change |a.posteriorMean y| ^ 2 - |a.posteriorMean y| ^ 4 = 0 at hy
  rw [sq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs] at hy
  have he : a.posteriorMean y ^ 2 * (1 - a.posteriorMean y) * (1 + a.posteriorMean y) = 0 := by
    linarith only [hy]
  rcases mul_eq_zero.mp he with he | he
  · rcases mul_eq_zero.mp he with he | he
    · exact Or.inl (by nlinarith [he])
    · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (by linarith))

private theorem erasure_quadrature (a : BinaryObservation Y) (ha : a.moment 1 = a.moment 2)
    (g : ℝ → ℝ) :
    (∫ y, g (a.posteriorMean y) ∂a.outputLaw) =
      g 0 + a.moment 1 * ((g 1 + g (-1))/2 - g 0) := by
  let u := (g 1 - g (-1))/2
  let v := (g 1 + g (-1))/2 - g 0
  have he : (fun y => g (a.posteriorMean y)) =ᵐ[a.outputLaw]
      fun y => g 0 + a.posteriorMean y * u + a.reliability y ^ 2 * v := by
    filter_upwards [erasure_support a ha] with y hy
    unfold reliability u v
    rcases hy with hy | hy | hy <;> rw [hy, sq_abs] <;> ring
  have hi : Integrable a.posteriorMean a.outputLaw := by
    refine Integrable.of_bound a.measurable_posteriorMean.aestronglyMeasurable 1 ?_
    filter_upwards [a.reliability_unit] with y hy
    exact hy.2
  have hz : (∫ y, a.posteriorMean y ∂a.outputLaw) = 0 := by
    simpa using a.setIntegral_posteriorMean MeasurableSet.univ
  have hu : Integrable (fun y => g 0 + a.posteriorMean y * u) a.outputLaw :=
    (integrable_const _).add (hi.mul_const u)
  rw [integral_congr_ae he, integral_add hu
      ((a.integrable_reliability_pow 2).mul_const v),
    integral_add (integrable_const _) (hi.mul_const u), integral_const,
    integral_mul_const, integral_mul_const, hz]
  simp [v, moment]

private theorem erasure_test (a : BinaryObservation Y) (b : BinaryObservation Z)
    (ha : a.moment 1 = a.moment 2) (hb : b.moment 1 = b.moment 2)
    (h : a.moment 1 = b.moment 1) (f : ℝ≥0∞ → ℝ≥0∞ → ℝ) :
    (∫ y, f (a.plusDensity y) (a.minusDensity y) ∂a.outputLaw) =
    (∫ z, f (b.plusDensity z) (b.minusDensity z) ∂b.outputLaw) := by
  let g (x : ℝ) := f (ENNReal.ofReal (1+x)) (ENNReal.ofReal (1-x))
  have hg {X : Type u} [MeasurableSpace X] (c : BinaryObservation X) :
      (fun y => f (c.plusDensity y) (c.minusDensity y)) =ᵐ[c.outputLaw]
      fun y => g (c.posteriorMean y) := by
    filter_upwards [c.density_toReal, c.plusDensity_ne_top, c.minusDensity_ne_top] with y hy hp hm
    unfold g
    rw [← hy.1, ← hy.2, ENNReal.ofReal_toReal hp, ENNReal.ofReal_toReal hm]
  rw [integral_congr_ae (hg a), integral_congr_ae (hg b),
    erasure_quadrature a ha, erasure_quadrature b hb, h]

theorem erasure_likelihood_eq (a : BinaryObservation Y) (b : BinaryObservation Z)
    (ha : a.moment 1 = a.moment 2) (hb : b.moment 1 = b.moment 2)
    (h : a.moment 1 = b.moment 1) : a.likelihoodObservation = b.likelihoodObservation := by
  apply eq_of_laws
  all_goals
    ext s hs
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    rw [← measureReal_def, ← measureReal_def, ← integral_indicator_one hs, ← integral_indicator_one hs]
    simp only [likelihoodObservation, mapStatistic,
      integral_map a.measurable_logLikelihood.aemeasurable
        (measurable_one.indicator hs).aestronglyMeasurable,
      integral_map b.measurable_logLikelihood.aemeasurable
        (measurable_one.indicator hs).aestronglyMeasurable]
  · rw [← integral_toReal_rnDeriv_mul a.plus_absolutelyContinuous,
      ← integral_toReal_rnDeriv_mul b.plus_absolutelyContinuous]
    exact erasure_test a b ha hb h (fun p q => p.toReal * s.indicator 1 (ENNReal.log (p/q)))
  · rw [← integral_toReal_rnDeriv_mul a.minus_absolutelyContinuous,
      ← integral_toReal_rnDeriv_mul b.minus_absolutelyContinuous]
    exact erasure_test a b ha hb h (fun p q => q.toReal * s.indicator 1 (ENNReal.log (p/q)))

theorem erasure_blackwell (a : BinaryObservation Y) (b : BinaryObservation Z)
    [StandardBorelSpace Y] [StandardBorelSpace Z]
    (ha : a.moment 1 = a.moment 2) (hb : b.moment 1 = b.moment 2)
    (h : a.moment 1 = b.moment 1) : a.DegradesTo b ∧ b.DegradesTo a := by
  obtain ⟨ha₁, ha₂⟩ := likelihood_equivalent a
  obtain ⟨hb₁, hb₂⟩ := likelihood_equivalent b
  rw [erasure_likelihood_eq a b ha hb h] at ha₁ ha₂
  exact ⟨ha₁.trans hb₂, hb₁.trans ha₂⟩

theorem bec_product_mem (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : p*q ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hp.1 hq.1, (mul_le_of_le_one_right hp.1 hq.2).trans hp.2⟩

theorem bec_union_mem (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) : 1-(1-p)*(1-q) ∈ Icc (0 : ℝ) 1 := by
  have h := bec_product_mem (1-p) (1-q) ⟨by linarith [hp.2], by linarith [hp.1]⟩
    ⟨by linarith [hq.2], by linarith [hq.1]⟩
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

theorem variable_bec_blackwell (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    let a := (binaryErasure p hp).variableNode (binaryErasure q hq)
    let b := binaryErasure (p*q) (bec_product_mem p q hp hq)
    a.DegradesTo b ∧ b.DegradesTo a := by
  apply erasure_blackwell
  all_goals
    simp only [moment_bec_variable, moment_binaryErasure _ _ 1 (by decide),
      moment_binaryErasure _ _ 2 (by decide)]
  ring

theorem check_bec_blackwell (p q : ℝ) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) :
    let a := (binaryErasure p hp).check (binaryErasure q hq)
    let b := binaryErasure (1-(1-p)*(1-q)) (bec_union_mem p q hp hq)
    a.DegradesTo b ∧ b.DegradesTo a := by
  apply erasure_blackwell
  all_goals
    simp only [moment_check, moment_binaryErasure _ _ 1 (by decide),
      moment_binaryErasure _ _ 2 (by decide)]
  ring

open InfoTheory.PaperProofs.UncoupledLdpcStabilityCounterexample in
/-- At every iteration the conditional LLR laws of the original recursive
observation coincide with those of the scalar erasure process. -/
theorem equality_de_likelihood (t : ℕ) :
    (densityVariable (monomialEdge 0) (monomialEdge 1)
      (binaryErasure (1/2) (by norm_num)) t).channel.likelihoodObservation =
      (binaryErasure (erasure t)
        ⟨(erasure_bounds t).1, (erasure_bounds t).2.trans (by norm_num)⟩).likelihoodObservation := by
  apply erasure_likelihood_eq
  · rw [equality_de_moment t 1 (by decide), equality_de_moment t 2 (by decide)]
  · rw [moment_binaryErasure _ _ 1 (by decide), moment_binaryErasure _ _ 2 (by decide)]
  · rw [equality_de_moment t 1 (by decide), moment_binaryErasure _ _ 1 (by decide)]

end InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation

open Lean InfoTheory.PaperProofs.UncoupledLdpcBpCapacity.BinaryObservation in
run_cmd do
  for result in [``erasure_support, ``erasure_likelihood_eq, ``erasure_blackwell,
      ``variable_bec_blackwell, ``check_bec_blackwell, ``equality_de_likelihood] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
