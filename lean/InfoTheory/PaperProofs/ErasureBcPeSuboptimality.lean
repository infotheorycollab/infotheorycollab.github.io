import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Defs
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.DualWeak
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Dual
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Gap
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.EntropyRatio
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseStep
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseConverse
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseProp
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseMain
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.TwoPhaseFinal
import InfoTheory.PaperProofs.ErasureBcPeSuboptimalitySupport.Reordering
import Lean

/-!
# Lean 4 Formalization of *The Packet-Evolution Inner Bound Is Strictly Inside the Outer Bound for Asymmetric Broadcast Erasure Channels With Feedback and Four or More Receivers*

Entry module re-exporting all formalized theorems, propositions, lemmas, and corollaries,
together with a compile-time `run_cmd` axiom guard certifying that every public paper result
depends **only** on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

## Verification map
- **Lemma 1** (`lem:relax`): `peRelaxed_convex`, `peRelaxed_isClosed`,
  `peRelaxed_isPolyhedron`, `peInnerBound_subset_peRelaxed` (`Defs.lean`).
- **Lemma 2** (`lem:duality`): `dual_conditions_valid` (`DualWeak.lean`).
- **Theorem 1** (`thm:dual`): `theorem_dual_valid`, `theorem_dual_valid_peInnerBound`,
  `theorem_dual_decomp` (`Dual.lean`).
- **Lemma 3 (analytic part)** (`lem:rstar`): `rStar_pos`, `rStar_ratio_rel`, `rVec_2_formula`,
  `rStar_tight_four`, `rStar_unique_four` (`Gap.lean`). (The 20 non-tight permutation
  inequalities are certified `NUMERIC` in exact symbolic/integer arithmetic and passed as an
  explicit hypothesis `h_out : rStar ε h0 h1 ∈ outerBound (indepLaw ε h0 h1)` to Theorem 2
  and Corollary 1.)
- **Theorem 2** (`thm:gap`): `gap_identity`, `gap_pos`, `theorem_gap_scale_bounds`,
  `theorem_gap_open_cone` (`Gap.lean`).
- **Corollary 1** (`cor:K5`): `peRelaxed_subset_outerBound` (`DualWeak.lean`),
  `corollary_K_ge_4`, `corollary_K_ge_4_unsorted` (`Gap.lean`).
- **Lemma 4** (`lem:ratio`): `erasure_ratio_ineq_bits`, `erasure_ratio_ineq` (`EntropyRatio.lean`).
- **Proposition 1** (`prop:twophase`): `phase2_converse_ineq` (`TwoPhaseStep.lean`),
  `phase2_converse_given_prefix` (`TwoPhaseMain.lean`), `prop_two_phase_converse` (`TwoPhaseFinal.lean`).
- **Lemma 5** (`lem:reorder`): `reorderToTwoPhase_err_le`, `lemma_reordering` (`Reordering.lean`).
- **Theorem 3** (`thm:uncoded`): `Psi_smul` (`TwoPhaseStep.lean`),
  `theorem_uncoded_first_converse` (`Reordering.lean`).
-/

section AxiomGuard

open Lean

private def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def guardedPaperDecls : List Name :=
  [ ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.peRelaxed_convex,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.peRelaxed_isClosed,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.peRelaxed_isPolyhedron,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.peInnerBound_subset_peRelaxed,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.dual_conditions_valid,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.peRelaxed_subset_outerBound,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_dual_valid,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_dual_valid_peInnerBound,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_dual_decomp,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.rStar_pos,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.rStar_ratio_rel,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.rVec_2_formula,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.rStar_tight_four,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.rStar_unique_four,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.gap_identity,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.gap_pos,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_gap_scale_bounds,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_gap_open_cone,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.corollary_K_ge_4,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.corollary_K_ge_4_unsorted,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.erasure_ratio_ineq_bits,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.erasure_ratio_ineq,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.Psi_smul,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.phase2_converse_ineq,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.phase2_converse_given_prefix,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.prop_two_phase_converse,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.reorderToTwoPhase_err_le,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.lemma_reordering,
    ``InfoTheory.PaperProofs.ErasureBcPeSuboptimality.theorem_uncoded_first_converse ]

run_cmd do
  for decl in guardedPaperDecls do
    let axioms ← Lean.collectAxioms decl
    for ax in axioms do
      if ax ∉ allowedAxioms then
        throwError "Declaration {decl} depends on disallowed axiom {ax}"

end AxiomGuard
