import Mathlib.Probability.Kernel.Composition.WithDensity

/-! Bayes factorization of the likelihood-tilted experiment. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {G J : Type*} [MeasurableSpace G] [MeasurableSpace J]

/-- The output density averaged over a prior on the selected index. -/
def likelihoodMarginal (ν : Measure J) (L : G → J → ℝ≥0∞) (g : G) : ℝ≥0∞ :=
  ∫⁻ i, L g i ∂ν

/-- The posterior on the index obtained by normalizing the likelihood. -/
def likelihoodPosterior (ν : Measure J) [IsProbabilityMeasure ν] (L : G → J → ℝ≥0∞) :
    Kernel G J :=
  (Kernel.const G ν).withDensity (fun g i => (likelihoodMarginal ν L g)⁻¹ * L g i)

private theorem measurable_posteriorDensity (ν : Measure J) [IsProbabilityMeasure ν]
    {L : G → J → ℝ≥0∞} (hL : Measurable (Function.uncurry L)) :
    Measurable (Function.uncurry (fun g i => (likelihoodMarginal ν L g)⁻¹ * L g i)) := by
  have hm : Measurable (likelihoodMarginal ν L) := hL.lintegral_prod_right
  exact (hm.comp measurable_fst).inv.mul hL

/-- In the likelihood model the normalized density is a probability kernel
at every output with positive, finite prior-averaged density. -/
theorem likelihoodPosterior_markov (ν : Measure J) [IsProbabilityMeasure ν]
    {L : G → J → ℝ≥0∞} (hL : Measurable (Function.uncurry L))
    (hpos : ∀ g, likelihoodMarginal ν L g ≠ 0)
    (hfin : ∀ g, likelihoodMarginal ν L g ≠ ⊤) :
    IsMarkovKernel (likelihoodPosterior ν L) := by
  refine ⟨fun g => ⟨?_⟩⟩
  rw [likelihoodPosterior, Kernel.withDensity_apply' _ (measurable_posteriorDensity ν hL)]
  rw [Kernel.const_apply, setLIntegral_univ, lintegral_const_mul _ (Measurable.of_uncurry_left hL)]
  change (likelihoodMarginal ν L g)⁻¹ * likelihoodMarginal ν L g = 1
  exact ENNReal.inv_mul_cancel (hpos g) (hfin g)

/-- Normalized likelihood rows make the averaged output density a probability law. -/
theorem likelihoodMarginal_probability (μ : Measure G) [IsProbabilityMeasure μ]
    (ν : Measure J) [IsProbabilityMeasure ν] {L : G → J → ℝ≥0∞}
    (hL : Measurable (Function.uncurry L))
    (hnorm : ∀ i, (∫⁻ g, L g i ∂μ) = 1) :
    IsProbabilityMeasure (μ.withDensity (likelihoodMarginal ν L)) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  unfold likelihoodMarginal
  rw [lintegral_lintegral_swap hL.aemeasurable]
  simp [hnorm]

/-- The likelihood tilt of the independent priors factors through the
averaged output density and the posterior index kernel. -/
theorem likelihoodPosterior_factor (μ : Measure G) [SFinite μ]
    (ν : Measure J) [IsProbabilityMeasure ν] {L : G → J → ℝ≥0∞}
    (hL : Measurable (Function.uncurry L))
    (hpos : ∀ g, likelihoodMarginal ν L g ≠ 0)
    (hfin : ∀ g, likelihoodMarginal ν L g ≠ ⊤) :
    (μ.prod ν).withDensity (Function.uncurry L) =
      μ.withDensity (likelihoodMarginal ν L) ⊗ₘ likelihoodPosterior ν L := by
  letI : IsMarkovKernel ((Kernel.const G ν).withDensity
      (fun g i => (likelihoodMarginal ν L g)⁻¹ * L g i)) :=
    likelihoodPosterior_markov ν hL hpos hfin
  have hm : Measurable (likelihoodMarginal ν L) := hL.lintegral_prod_right
  have hf := Measure.withDensity_compProd_withDensity
    (μ := μ) (κ := Kernel.const G ν) hm (measurable_posteriorDensity ν hL)
  rw [Measure.compProd_const] at hf
  refine Eq.trans ?_ hf.symm
  apply withDensity_congr_ae
  exact Filter.Eventually.of_forall fun p =>
    (ENNReal.mul_inv_cancel_left (hpos p.1) (hfin p.1)).symm

/-- For a finite uniform prior the posterior uses the unweighted sum of
the codeword likelihoods in the denominator. -/
theorem likelihoodPosterior_uniform_singleton [Fintype J] [MeasurableSingletonClass J]
    (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {L : G → J → ℝ≥0∞} (hL : Measurable (Function.uncurry L))
    (g : G) (j : J) (hpos : likelihoodMarginal ν L g ≠ 0)
    (hfin : likelihoodMarginal ν L g ≠ ⊤) (hrows : ∀ i, L g i ≠ ⊤) :
    likelihoodPosterior ν L g {j} = L g j / ∑ i, L g i := by
  let S := ∑ i, L g i
  let k : ℝ≥0∞ := (Fintype.card J : ℝ≥0∞)⁻¹
  have hm : likelihoodMarginal ν L g = S * k := by
    rw [likelihoodMarginal, lintegral_fintype]
    simp only [hν, S, k, Finset.sum_mul]
  have hs₀ : S ≠ 0 := fun h => hpos (by rw [hm, h, zero_mul])
  have hs₁ : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun i _ => hrows i
  have hj : likelihoodPosterior ν L g {j} = (likelihoodMarginal ν L g)⁻¹ * L g j * k := by
    rw [likelihoodPosterior, Kernel.withDensity_apply' _ (measurable_posteriorDensity ν hL),
      Kernel.const_apply, lintegral_singleton, hν]
  change _ = L g j / S
  apply (ENNReal.eq_div_iff hs₀ hs₁).mpr
  rw [hj]
  calc
    _ = ((likelihoodMarginal ν L g)⁻¹ * (S * k)) * L g j := by ac_rfl
    _ = _ := by rw [← hm, ENNReal.inv_mul_cancel hpos hfin, one_mul]

end

open Lean in
run_cmd do
  for decl in #[``likelihoodPosterior_markov, ``likelihoodMarginal_probability,
      ``likelihoodPosterior_factor, ``likelihoodPosterior_uniform_singleton] do
    let extra := (← Lean.collectAxioms decl).filter fun ax =>
      !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
