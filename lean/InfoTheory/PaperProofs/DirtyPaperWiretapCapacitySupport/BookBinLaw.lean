import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! The law of any message's bin in the iid Gaussian codebook ensemble. -/

open MeasureTheory Set

namespace InfoTheory.PaperProofs.DirtyPaperWiretapCapacity

/-- Taking the rows of one message leaves an iid book with the same word law. -/
theorem book_bin_law {M J X : Type*} [Fintype M] [Fintype J] [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (m : M) :
    (Measure.pi fun _ : M × J => μ).map (fun w j => w (m,j)) =
      Measure.pi (fun _ : J => μ) := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  have hf : Measurable (fun w : M × J → X => fun j : J => w (m,j)) :=
    Measurable.of_eval fun j => measurable_pi_apply (m,j)
  let u : M × J → Set X := fun p => if p.1 = m then s p.2 else univ
  have he : (fun w : M × J → X => fun j : J => w (m,j)) ⁻¹' Set.pi univ s =
      Set.pi univ u := by
    ext w
    simp only [mem_preimage, mem_univ_pi]
    constructor
    · intro h p
      by_cases hp : p.1 = m
      · have heq : (m, p.2) = p := Prod.ext hp.symm rfl
        simpa [u, hp, heq] using h p.2
      · simp [u,hp]
    · intro h j
      simpa [u] using h (m,j)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he, Measure.pi_pi, Fintype.prod_prod_type]
  rw [Finset.prod_eq_single m]
  · simp [u]
  · intro q _ hq
    simp [u,hq]
  · simp

open Lean in
run_cmd do
  let ax ← Lean.collectAxioms ``book_bin_law
  let extra := ax.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
  unless extra.isEmpty do
    throwError "book_bin_law depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.DirtyPaperWiretapCapacity
