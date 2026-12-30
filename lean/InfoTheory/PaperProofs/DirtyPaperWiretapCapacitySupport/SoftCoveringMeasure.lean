import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.SoftCovering
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

/-! The soft-covering density expressions are actual probability measures. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]

/-- The output measure corresponding to the uniform mixture of codewords. -/
noncomputable def coveredOutput (ν : Measure V) (L : V × U → ℝ)
    {m : ℕ} (w : Fin m → U) : Measure V :=
  ν.withDensity (fun y => ENNReal.ofReal (sampleMean (fun x => L (y,x)) w))

private theorem covered_ratio_integrable (ν : Measure V) {m : ℕ} (L : V × U → ℝ)
    (hi : ∀ x, Integrable (fun y => L (y,x)) ν) (w : Fin m → U) :
    Integrable (fun y => sampleMean (fun x => L (y,x)) w) ν := by
  unfold sampleMean
  exact (integrable_finsetSum _ fun i _ => hi (w i)).const_mul _

private theorem covered_ratio_nonneg {m : ℕ} (L : V × U → ℝ)
    (hn : ∀ y x, 0 ≤ L (y,x)) (w : Fin m → U) (y : V) :
    0 ≤ sampleMean (fun x => L (y,x)) w := by
  unfold sampleMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hn y (w i))

/-- Each nonempty deterministic codebook induces a probability output law
when every channel likelihood is normalized. -/
theorem coveredOutput_probability (ν : Measure V) {m : ℕ} (hm : 0 < m)
    (L : V × U → ℝ) (hi : ∀ x, Integrable (fun y => L (y,x)) ν)
    (hn : ∀ y x, 0 ≤ L (y,x)) (h₁ : ∀ x, (∫ y, L (y,x) ∂ν) = 1)
    (w : Fin m → U) : IsProbabilityMeasure (coveredOutput ν L w) := by
  constructor
  rw [coveredOutput, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (covered_ratio_integrable ν L hi w)
      (Filter.Eventually.of_forall (covered_ratio_nonneg L hn w))]
  have h : (∫ y, sampleMean (fun x => L (y,x)) w ∂ν) = 1 := by
    unfold sampleMean
    rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi (w i))]
    simp only [h₁, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hm.ne')
  rw [h, ENNReal.ofReal_one]

/-- The density-based expected-TV expression in soft covering is exactly
the expected half total variation distance of the physical output measure. -/
theorem expectedTV_eq_coveredOutput_distance (μ : Measure U) (ν : Measure V)
    [IsProbabilityMeasure ν] {m : ℕ} (L : V × U → ℝ)
    (hi : ∀ x, Integrable (fun y => L (y,x)) ν) (hn : ∀ y x, 0 ≤ L (y,x)) :
    expectedTV μ ν m L = ∫ w, tvDist (coveredOutput ν L w) ν / 2 ∂books μ m := by
  rw [expectedTV, ← integral_div]
  apply integral_congr_ae
  filter_upwards with w
  let f := fun y => sampleMean (fun x => L (y,x)) w
  have hf : Integrable f ν := covered_ratio_integrable ν L hi w
  have hfn : ∀ y, 0 ≤ f y := covered_ratio_nonneg L hn w
  have hF : Integrable (fun y => ENNReal.ofReal (f y)) ν := by
    refine ⟨(ENNReal.measurable_ofReal.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable, ?_⟩
    change (∫⁻ y, ENNReal.ofReal (f y) ∂ν) < ∞
    rw [← ofReal_integral_eq_lintegral_ofReal hf (Filter.Eventually.of_forall hfn)]
    exact ENNReal.ofReal_lt_top
  change (∫ y, |f y - 1| ∂ν) / 2 = _
  rw [coveredOutput, tvDist_withDensity_self_eq_integral hF]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun y => by
    change |f y - 1| = |1 - (ENNReal.ofReal (f y)).toReal|
    rw [ENNReal.toReal_ofReal (hfn y), abs_sub_comm]

open Lean in
run_cmd do
  for result in #[``coveredOutput_probability, ``expectedTV_eq_coveredOutput_distance] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
