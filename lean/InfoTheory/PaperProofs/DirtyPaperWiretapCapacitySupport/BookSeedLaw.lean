import InfoTheory.PaperProofs.DirtyPaperWiretapCapacitySupport.BookPosteriorKernel

/-! A common measurable realization of the fixed-book encoder posteriors. -/

open MeasureTheory ProbabilityTheory Function unitInterval
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- One uniform seed sampler represents the exact Gaussian bin posterior
for every fixed book, including when the book will be drawn randomly. -/
theorem exists_bookPosterior_sampler {M J : Type*} [Fintype M] [MeasurableSpace M]
    [MeasurableSingletonClass M] [Fintype J] [Nonempty J] [MeasurableSpace J]
    [MeasurableSingletonClass J] [StandardBorelSpace J] {n : ℕ}
    (ν : Measure J) [IsProbabilityMeasure ν]
    (hν : ∀ j, ν {j} = (Fintype.card J : ℝ≥0∞)⁻¹) (a b ρ c : ℝ) :
    ∃ draw : BookState M J n → I → J, Measurable (uncurry draw) ∧
      (∀ z, volume.map (draw z) = bookPosteriorKernel ν a b ρ c z) ∧
      ∀ (w : M × J → Fin n → ℝ) (μ : Measure (M × (Fin n → ℝ))), IsProbabilityMeasure μ →
        let ins := fun p : M × (Fin n → ℝ) => (w,p)
        let K := (bookPosteriorKernel (M := M) (n := n) ν a b ρ c).comap ins (by fun_prop)
        (μ.prod volume).map (fun p => (p.1, draw (ins p.1) p.2)) = μ ⊗ₘ K := by
  let K := bookPosteriorKernel (M := M) (n := n) ν a b ρ c
  haveI : IsMarkovKernel K := bookPosteriorKernel_markov ν hν a b ρ c
  obtain ⟨draw,hd,hK⟩ := K.exists_measurable_map_eq_unitInterval
  refine ⟨draw,hd,hK,?_⟩
  intro w μ hμ ins K'
  letI := hμ
  have hIns : Measurable ins := by unfold ins; fun_prop
  exact kernel_seed_law K' (fun p => draw (ins p))
    (hd.comp ((hIns.comp measurable_fst).prodMk measurable_snd))
    (fun p => hK (ins p)) μ

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``exists_bookPosterior_sampler
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "exists_bookPosterior_sampler depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
