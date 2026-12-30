import InfoTheory.PaperProofs.SystematicPolarEncoderComplexitySupport.MultiplyAddCircuit
import Mathlib.Analysis.Complex.Basic

/-! The explicit leaf-moment and local-evaluation stages of the Cauchy circuit. -/

open scoped BigOperators

namespace InfoTheory.PaperProofs.SystematicPolarEncoderComplexity

/-- Leaf multipoles combine all B charges in each box for every order r.
    The fixed charge scales may be included in these coefficients. -/
theorem multipole_leaf_moments_circuit {I Box : Type*} [Fintype Box] {B p : ℕ}
    (S : Set ((I → ℂ) → ℂ)) (charge : Box × Fin B → (I → ℂ) → ℂ)
    (scale offset : Box × Fin B → ℂ) (h0 : (fun _ => (0 : ℂ)) ∈ S)
    (hCharge : ∀ j, charge j ∈ S) :
    ∃ T, MultiplyAddSteps S (Fintype.card Box * p * B) T ∧
      ∀ i : Box, ∀ r : Fin p,
        (fun x => ∑ j : Fin B, scale (i,j) * offset (i,j) ^ r.val * charge (i,j) x) ∈ T := by
  classical
  let inputs (i : Box) : Fin B ↪ Box × Fin B := ⟨fun j => (i,j), fun _ _ h => congrArg Prod.snd h⟩
  let supports (t : Box × Fin p) := (Finset.univ : Finset (Fin B)).map (inputs t.1)
  let coeff (t : Box × Fin p) (j : Box × Fin B) := scale j * offset j ^ t.2.val
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) (Finset.univ : Finset (Box × Fin p))
    supports charge coeff (fun _ _ => 0) (fun _ _ => h0) (fun _ _ j _ => hCharge j)
  refine ⟨T, ?_, ?_⟩
  · simpa [supports, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] using hT
  · intro i r
    have hInput (j : Fin B) : inputs i j = (i,j) := rfl
    simpa only [supports, coeff, Finset.sum_map, hInput, add_zero] using hOut (i,r) (Finset.mem_univ _)

/-- Evaluate the degree-(p−1) local polynomial in the containing box for
    every target, retaining the prior exact contribution as an accumulator. -/
theorem multipole_local_evaluate_circuit {I Box Target : Type*} [Fintype Target] {p : ℕ}
    (S : Set ((I → ℂ) → ℂ)) (containing : Target → Box) (offset : Target → ℂ)
    (terms : Box × Fin p → (I → ℂ) → ℂ) (prior : Target → (I → ℂ) → ℂ)
    (hTerm : ∀ j, terms j ∈ S) (hPrior : ∀ j, prior j ∈ S) :
    ∃ T, MultiplyAddSteps S (Fintype.card Target * p) T ∧
      ∀ i : Target,
        (fun x => (∑ r : Fin p, offset i ^ r.val * terms (containing i,r) x) + prior i x) ∈ T := by
  classical
  let inputs (i : Target) : Fin p ↪ Box × Fin p :=
    ⟨fun r => (containing i,r), fun _ _ h => congrArg Prod.snd h⟩
  let supports (i : Target) := (Finset.univ : Finset (Fin p)).map (inputs i)
  let coeff (i : Target) (j : Box × Fin p) := offset i ^ j.2.val
  obtain ⟨T,hT,hOut⟩ := MultiplyAddSteps.weightedLayer (S := S) (Finset.univ : Finset Target)
    supports terms coeff prior (fun i _ => hPrior i) (fun _ _ j _ => hTerm j)
  refine ⟨T, ?_, ?_⟩
  · simpa [supports, Fintype.card_fin, nsmul_eq_mul] using hT
  · intro i
    have hInput (r : Fin p) : inputs i r = (containing i,r) := rfl
    simpa only [supports, coeff, Finset.sum_map, hInput] using hOut i (Finset.mem_univ _)

end InfoTheory.PaperProofs.SystematicPolarEncoderComplexity
