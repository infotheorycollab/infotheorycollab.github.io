import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Defs
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.LatticeBall
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.VandermondeLift
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.Stability
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.SliceGeometry
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.DegreeApprox
import InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngletonSupport.CopyProgram
import Lean

/-!
# Quantitative Double-Markov Stability, Slice Geometry, and Uniform Copy-Program Obstructions for the Four-Variable Entropy Region

Entry module for the Lean 4 formalization of `paper/entropy-region-double-markov-ingleton/main.tex`.

## Paper-to-Lean Verification Map

* **Lemma 1** (Symmetrized DFZ inequality & profile reduction):
  `lemma_dfz_symmetrized`, `lemma_dfz_profile` (`Defs.lean`).
* **Proposition 1** (Asymmetric Vandermonde lift):
  `prop_asymmetric_vandermonde_lift_field`, `prop_asymmetric_vandermonde_lift` (`VandermondeLift.lean`).
* **Lemma 2 / Appendix A** (Lattice-ball volume bounds & greedy packing):
  `lemma_lattice_ball_sandwich`, `lemma_lattice_ball_packing`, `lemma_lattice_ball_asymptotics` (`LatticeBall.lean`).
* **Theorem 1** (Quantitative stability of double-Markov Ingleton rigidity):
  `thm_stability_upper`, `thm_stability_lower` (`Stability.lean`).
* **Theorem 2** (Geometry of the two-dimensional slice `B(x)`):
  `thm_slice_dfz_envelope`, `thm_slice_lattice_inner`, `thm_slice_cyclic_obstruction` (`SliceGeometry.lean`).
* **Theorem 3** (Algebraic-degree and halfspace approximation bounds):
  `thm_degree_lower`, `thm_degree_upper` (`DegreeApprox.lean`).
* **Theorem 4** (Uniform obstruction for all bounded-variable copy programs):
  `inAlmostEntropicCone_subset_copyCone`, `copyProgram_zero_defect_height`,
  `thm_bounded_copy_obstruction` (`CopyProgram.lean`).
-/

open Lean in
run_cmd do
  for result in #[
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.lemma_dfz_symmetrized,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.lemma_dfz_profile,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.prop_asymmetric_vandermonde_lift_field,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.prop_asymmetric_vandermonde_lift,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.lemma_lattice_ball_sandwich,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.lemma_lattice_ball_packing,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.lemma_lattice_ball_asymptotics,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_stability_upper,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_stability_lower,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_slice_dfz_envelope,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_slice_lattice_inner,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_slice_cyclic_obstruction,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_degree_lower,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_degree_upper,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.inAlmostEntropicCone_subset_copyCone,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.copyProgram_zero_defect_height,
      ``InfoTheory.PaperProofs.EntropyRegionDoubleMarkovIngleton.thm_bounded_copy_obstruction] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
