import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianLikelihoodPosterior
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.GaussianStateBlock
import Mathlib.Probability.Kernel.Composition.WithDensity

/-! The state-to-index kernel of the ideal fixed-bin experiment. -/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

private theorem swap_density_joint {J G : Type*} [MeasurableSpace J] [MeasurableSpace G]
    (ν : Measure J) [IsProbabilityMeasure ν] (μ : Measure G) [IsProbabilityMeasure μ]
    (K : Kernel J G) [IsMarkovKernel K] (L : G → J → ℝ≥0∞)
    (hL : Measurable (Function.uncurry L))
    (hK : ∀ j, K j = μ.withDensity (fun g => L g j)) :
    (ν ⊗ₘ K).map Prod.swap = (μ.prod ν).withDensity (Function.uncurry L) := by
  let D := fun j g => L g j
  have hD : Measurable (Function.uncurry D) := hL.comp measurable_swap
  have he : K = (Kernel.const J μ).withDensity D := by
    ext1 j
    rw [Kernel.withDensity_apply _ hD, Kernel.const_apply]
    exact hK j
  have : IsMarkovKernel ((Kernel.const J μ).withDensity D) := he ▸ inferInstance
  have h := Measure.compProd_withDensity (μ := ν) (κ := Kernel.const J μ) hD
  rw [Measure.compProd_const] at h
  rw [he, h]
  ext s hs
  rw [Measure.map_apply measurable_swap hs, withDensity_apply _ (measurable_swap hs),
    withDensity_apply _ hs]
  have hmp : MeasurePreserving (Prod.swap : J × G → G × J) (ν.prod μ) (μ.prod ν) :=
    Measure.measurePreserving_swap
  exact hmp.setLIntegral_comp_preimage hs hL

/-- Starting with a uniform bin index and drawing the physical conditional
state gives the covered state marginal followed by the likelihood posterior. -/
theorem gaussian_ideal_posterior_factor {n : ℕ} {J : Type*} [Fintype J] [Nonempty J]
    [MeasurableSpace J] [MeasurableSingletonClass J]
    (ν : Measure J) [IsProbabilityMeasure ν] (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {r : ℝ} (hr : 0 < r) (k ℓ : ℝ) (w : J → Fin n → ℝ) :
    let u := r + (k-ℓ)^2
    let a := sqrt u
    let ρ := (k-ℓ)/a
    let c := sqrt (r/u)
    let μ := books (normalSD 1) n
    let L := gaussianBookLikelihood a 1 ρ c w
    let K := gaussianAffineRows (n := n) ((k-ℓ)/u) (r/u).toNNReal
    ((ν ⊗ₘ K.comap w (measurable_of_countable w)).map Prod.swap) =
      μ.withDensity (likelihoodMarginal ν L) ⊗ₘ likelihoodPosterior ν L := by
  intro u a ρ c μ L K
  have hc : 0 < c := by unfold c u; positivity
  have hL : Measurable (Function.uncurry L) := by
    apply measurable_from_prod_countable_left
    intro j
    unfold L gaussianBookLikelihood blockLog gaussianIota
    fun_prop
  have hrow (j : J) : (K.comap w (measurable_of_countable w)) j =
      μ.withDensity (fun g => L g j) := by
    rw [Kernel.comap_apply]
    exact (ComparisonLaw.auxiliary_state_likelihood hr k ℓ (w j)).symm
  exact (swap_density_joint ν μ _ L hL hrow).trans
    (gaussianBook_posterior ν hν (a := a) (b := 1) (ρ := ρ) one_pos hc w).2.2.1

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``gaussian_ideal_posterior_factor
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "gaussian_ideal_posterior_factor depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
