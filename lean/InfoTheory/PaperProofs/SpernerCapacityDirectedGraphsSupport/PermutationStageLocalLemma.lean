import InfoTheory.PaperProofs.SpernerCapacityDirectedGraphsSupport.PermutationCanonicalStars

/-! The local lemma reduces a permutation stage to the actual atom masses. -/

noncomputable section

open scoped Classical
open InfoTheory

namespace InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs

/-- A bad atom comes with its residual-degree center. -/
abbrev HighDegreeAtomIndex {n : ℕ} (k : ℕ) (T H : DiGraph (Fin n)) (t : ℕ) :=
  Σ v : Fin n, highDegreeStarAtoms (k := k) T H v t

/-- Avoiding every high-degree atom leaves every center below the cutoff. -/
theorem perm_stage_of_atom_mass (hLLL : HarrisSrinivasanLLLInput.{0}) {n k t : ℕ}
    (T H : DiGraph (Fin n))
    (hMass : ∀ a : HighDegreeAtomIndex k T H t,
      permClosedNhdMass (fun b : HighDegreeAtomIndex k T H t => b.2.1) a ≤ (1 : ℝ) / 2) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ v : Fin n,
      demandIncidentDegree (residualDemand T H π) v < t := by
  obtain ⟨π, hπ⟩ := hLLL.exists_avoiding (n := n) (k := k) (ι := HighDegreeAtomIndex k T H t)
    (fun b => b.2.1) hMass
  refine ⟨π, fun v => lt_of_not_ge ?_⟩
  intro hv
  obtain ⟨A, hA, hCanonical⟩ := (highDegree_iff_exists_starAtom T H v t π).mp hv
  exact hπ ⟨v, ⟨A, hA⟩⟩ hCanonical

end InfoTheory.PaperProofs.SpernerCapacityDirectedGraphs
