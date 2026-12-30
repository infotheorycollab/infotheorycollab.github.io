import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Defs
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.CitedInputs
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeEquiv
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.SubtreeReduction
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.ConicPalette
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.PotentialColoring
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.DepthBound
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.MixingLinesPrune
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.MixingLinesCells
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.MixingLinesThm
import InfoTheory.PaperProofs.MulticastNetworkCodeFieldSizeSupport.Separations

/-!
# Structural Field-Size Upper Bounds and Strict Separations for Rate-3 Multicast Network Coding

Guarded entry module for `paper/multicast-network-code-field-size/main.tex`
(Lean counterparts for Lemmas 1–7, Theorems 1–4 and Corollary 1; see the manuscript's
coverage ledger for remaining gaps. Proposition 1 has an exact finite-field certificate):

- **Cited external input (Eq. (1), Fragouli–Soljanin rate-2 threshold):**
  `fragouli_soljanin_sInf_eq`, `fragouli_soljanin_values`
- **Lemma 1 (`lem:subtree` — Subtree-DAG equivalence):**
  `exists_reduced_subtree_dag`, `lemma1_part1`, `lemma1_part2_of_kappa`
- **Lemma 2 (`lem:submod` — Min-cut submodularity and closure):**
  `lemma2_part1`, `lemma2_part2`
- **Lemma 3 (`lem:arc` — Single-step projective arc lemma):**
  `lemma3_arc_k1`
- **Lemma 4 (`lem:palette` — Conic-involution palette lemma):**
  `lemma4_palette_general`
- **Lemma 5 (`lem:potential` — Potential-guided coloring):**
  `lemma5_potential_coloring`
- **Theorem 1 (`thm:k2` — Bounded min-cut-2 coding subtrees):**
  `theorem1_minimal_subtree_bounds`
- **Corollary 1 (`cor:k2-growth` — Sub-root growth for `k_2 = O(N^{1/2-ε})`):**
  `corollary1_minimal_k2_growth`
- **Theorem 2 (`thm:depth` — Bounded-depth field-size bound + Jaggi universal bound):**
  `theorem2_ancestor_count`, `theorem2_bounded_depth`,
  `jaggi_universal_bound`, `qMin_le_nextPrimePower`
- **Lemma 6 (`lem:lines-prune` — Generic binary circuits, anchors, pruning, conflict coloring):**
  `lemma6_part1_distinct_and_lines`, `lemma6_part1_anchors`,
  `lemma6_part2_geometric_pruning`, `degeneracy_coloring`,
  `lemma6_part3_conflict_coloring`
- **Lemma 7 (`lem:lines-cells` — Collinearity-free cyclic-chart cells):**
  `lemma7_cells`
- **Theorem 3 (`thm:lines` — Bounded mixing-line bound and `r = 1` sharpness):**
  `GenericBinaryCircuitOf.liftToCode`, `theorem3_lines_bound`, `theorem3_lines_sharpness_r1`
- **Theorem 4 (`thm:sep` — Strict separations for rate 3 vs. rate 2):**
  `theorem4_separations`
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.MulticastNetworkCodeFieldSize
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
