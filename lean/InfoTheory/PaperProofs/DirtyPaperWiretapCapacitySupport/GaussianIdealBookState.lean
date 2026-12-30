import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookStateTV
import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.PhysicalPosteriorFactor

/-! The ideal experiment with an independent uniform index in the chosen bin. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

noncomputable section

variable {M J : Type*} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    [Fintype J] [Nonempty J] [MeasurableSpace J] [MeasurableSingletonClass J] {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℝ

/-- Starting with a uniform index and sampling the physical state kernel,
conditional on that entry of the bin, is the ideal fixed-book law. -/
def idealBookStateKernel (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ)
    (v : NNReal) (w : M × J → V n) : Kernel M (V n × J) where
  toFun m := (ν ⊗ₘ (gaussianAffineRows d v).comap (fun j => w (m,j))
    (measurable_of_countable _)).map Prod.swap
  measurable' := measurable_of_countable _

instance (ν : Measure J) [IsProbabilityMeasure ν] (d : ℝ) (v : NNReal)
    (w : M × J → V n) : IsMarkovKernel (idealBookStateKernel ν d v w) :=
  ⟨fun _ => (Measure.isProbabilityMeasure_map_iff measurable_swap.aemeasurable).mpr inferInstance⟩

/-- The same law can be sampled by drawing the covered state marginal and
then the physical likelihood posterior. -/
theorem idealBookState_factor (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹)
    {r : ℝ} (hr : 0 < r) (k ℓ : ℝ) (w : M × J → V n) :
    let u := r+(k-ℓ)^2
    let a := Real.sqrt u
    let ρ := (k-ℓ)/a
    let c := Real.sqrt (r/u)
    let post := (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)
    idealBookStateKernel ν ((k-ℓ)/u) (r/u).toNNReal w =
      bookStateCoverKernel ν a 1 ρ c w ⊗ₖ post := by
  intro u a ρ c post
  have hc : 0 < c := by unfold c u; positivity
  have : IsMarkovKernel (bookStateCoverKernel ν a 1 ρ c w) :=
    bookStateCover_markov ν hν one_pos hc w
  have : IsMarkovKernel (bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c) :=
    bookPosteriorKernel_markov ν hν a 1 ρ c
  have : IsMarkovKernel post := inferInstanceAs (IsMarkovKernel
    ((bookPosteriorKernel (M := M) (n := n) ν a 1 ρ c).comap
      (fun z : M × V n => (w,z)) (by fun_prop)))
  ext1 m
  rw [Kernel.compProd_apply_eq_compProd_sectR]
  have hs : post.sectR m =
      likelihoodPosterior ν (gaussianBookLikelihood a 1 ρ c (fun j => w (m,j))) := by
    ext1 g
    rw [Kernel.sectR_apply]
    change bookPosteriorKernel ν a 1 ρ c (w,m,g) = _
    exact bookPosteriorKernel_apply ν a 1 ρ c (w,m,g)
  rw [hs]
  exact gaussian_ideal_posterior_factor ν hν hr k ℓ (fun j => w (m,j))

open Lean in
run_cmd do
  for decl in #[``idealBookStateKernel, ``idealBookState_factor] do
    let ax ← Lean.collectAxioms decl
    let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{decl} depends on disallowed axioms: {extra}"

end

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
