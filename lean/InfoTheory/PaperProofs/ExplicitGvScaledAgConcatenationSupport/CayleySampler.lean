import InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenationSupport.CayleyAndWalk
import Lean.Util.CollectAxioms

/-! Exact binary seed lengths and the induced Cayley step distributions. -/

open Finset
open scoped BigOperators

namespace InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

/-- Read `e + 1` bits as a generator index and a sign. -/
def cayleyEdgeBitsEquiv (e : ℕ) : (Fin (e + 1) → Fin 2) ≃ Fin (2 ^ e) × Fin 2 :=
  finFunctionFinEquiv.trans
    ((finCongr (pow_succ (2 : ℕ) e)).trans finProdFinEquiv.symm)

/-- A flat string of exactly `steps * (e + 1)` bits gives one independently
uniform generator label per step when the bits are uniform. -/
def cayleyWalkBitsEquiv (steps e : ℕ) :
    (Fin (steps * (e + 1)) → Fin 2) ≃ (Fin steps → Fin (2 ^ e) × Fin 2) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Fin 2))).trans
    ((Equiv.curry (Fin steps) (Fin (e + 1)) (Fin 2)).trans
      (Equiv.piCongrRight fun _ => cayleyEdgeBitsEquiv e))

/-- Apply the positive or negative generator associated with a label. -/
def cayleyEdgeResidue {N₀ ℓ : ℕ} (gs : Fin ℓ → Fin N₀) (x : Fin N₀)
    (label : Fin ℓ × Fin 2) : ZMod N₀ :=
  if label.2 = 0 then (x.val : ZMod N₀) + (gs label.1).val
  else (x.val : ZMod N₀) - (gs label.1).val

/-- Uniform edge labels induce the normalized Cayley transition, including
loops and repeated generators. -/
theorem cayleyMatrix_eq_uniform_edge_labels {N₀ ℓ : ℕ} (gs : Fin ℓ → Fin N₀)
    (x y : Fin N₀) :
    cayleyMatrix N₀ ℓ gs x y =
      (2 * (ℓ : ℝ))⁻¹ * ∑ label : Fin ℓ × Fin 2,
        (if (y.val : ZMod N₀) = cayleyEdgeResidue gs x label then (1 : ℝ) else 0) := by
  rw [cayleyMatrix, Fintype.sum_prod_type]
  congr 1
  refine sum_congr rfl fun label _ => ?_
  rw [Fin.sum_univ_two]
  simp [cayleyEdgeResidue]

end InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation

open Lean InfoTheory.PaperProofs.ExplicitGvScaledAgConcatenation in
run_cmd do
  for decl in [``cayleyEdgeBitsEquiv, ``cayleyWalkBitsEquiv, ``cayleyEdgeResidue,
      ``cayleyMatrix_eq_uniform_edge_labels] do
    let axioms ← collectAxioms decl
    unless axioms.all (#[``propext, ``Classical.choice, ``Quot.sound].contains ·) do
      throwError "Unexpected axioms for {decl}: {axioms}"
