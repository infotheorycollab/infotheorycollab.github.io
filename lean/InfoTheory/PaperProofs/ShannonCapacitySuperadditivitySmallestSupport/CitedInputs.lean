import InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallestSupport.BasicTools

/-!
# Cited External Theorems and Certified Finite Census Interface

Packages the classical external theorem cited in the manuscript — Lovász's Weak Perfect Graph
Theorem (Lovász 1972, *J. Combin. Theory Ser. B* 13(2):95–98) — as an explicit `Prop` hypothesis
structure (never a custom `axiom`), together with the interface for the finite `2¹¹ = 2048`
two-vertex `C₅`-extension census certified by exact arithmetic in `code/verify_certificates.py`.
-/

namespace InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest

open InfoTheory InfoTheory.Known

/-- **Lovász's Perfect Graph Theorem (1972):**
Every finite graph `G` with `α(G) < χ̄(G)` (i.e., not admitting a clique cover of size `α(G)`)
contains a minimally imperfect induced subgraph `M` on `S ⊆ V` satisfying
`α(M) ≥ 2`, `ω(M) ≥ 2`, and `|S| = α(M) · ω(M) + 1`. -/
structure LovaszPerfectGraphTheorem : Prop where
  exists_minimally_imperfect :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ¬ HasCliqueCover G (indepNumber G) →
      ∃ S : Finset V,
        let M := G.induce (S : Set V)
        2 ≤ indepNumber M ∧
        2 ≤ indepNumber Mᶜ ∧
        S.card = indepNumber M * indepNumber Mᶜ + 1

end InfoTheory.PaperProofs.ShannonCapacitySuperadditivitySmallest
