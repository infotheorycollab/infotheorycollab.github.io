import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Shells
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Parity
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.SliceMoment
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Crossing
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.TruncCone
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Comparison
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Slice
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Envelope
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Lattice
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.CitedInputs
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.ParityExact
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.SliceBody
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Bootstrap
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Isotropic
import InfoTheory.PaperProofs.LatticeQuantizerSliceCapSupport.Kmono
import Lean
/-! The lattice quantizer slice and spherical-cap estimates.

Paper-to-Lean map (numbering of the paper):
* Proposition 1: `isotropic_near_min`.
* Lemma 1: `exists_relFinset`, `voronoi_eq_rel`, `IsRel.not_two`, `IsRel.pair`, `rel_card_le`,
  `IsRel.foot`, `voronoi_slab`.
* Proposition 2: `parity_exact`.
* Lemma 2: `comparison_sq_le`, `comparison_sq_lt`.
* Lemma 3: `lemma2_uncond` (given `BrunnSlices`).
* Lemma 4: `m1_strictMonoOn`, `m2_strictMonoOn`, `Phi_strictAntiOn`.
* Theorem 1: `theorem1_slice` (given `BrunnSlices`).
* Theorem 2: `envelope`.
* Lemma 5: `Kslice_antitone`, `Kslice_le`.
* Corollary 1: `corollary1`, `corollary1_q0` (given `BrunnSlices`, `PolarFacetAveraging`).

The two cited classical inputs `BrunnSlices` and `PolarFacetAveraging` are defined in
`LatticeQuantizerSliceCapSupport/CitedInputs.lean` and appear only as explicit hypotheses. -/
namespace InfoTheory.PaperProofs.LatticeQuantizerSliceCap
run_cmd do
  for result in #[``radialQuadratic_integral, ``shellBase_deriv, ``shellBase_strictMonoOn,
      ``shellBase_strictAntiOn, ``capShellDeficit_cutoff, ``capShellDeficit_exact, ``capShellDeficit_anti,
      ``capShell_strictMonoOn, ``capShell_strictAntiOn, ``capShell_two_roots,
      ``parity_two_candidate, ``parity_zero_infDist, ``parity_two_candidate_expected,
      ``slice_secondMoment_of_two_crossings,
      ``isotropic_near_min, ``stretch_bound, ``nsmSet_nonempty,
      ``exists_relFinset, ``voronoi_eq_rel, ``voronoi_of_rel, ``IsRel.not_two, ``IsRel.pair,
      ``IsRel.foot, ``voronoi_slab, ``exists_residueSys_rel, ``rel_sum_le, ``rel_card_le,
      ``voronoi_isAddFundamentalDomain, ``parity_exact,
      ``comparison_sq_le, ``comparison_sq_lt, ``uncond_density, ``slice_density,
      ``lemma2_uncond, ``m1_strictMonoOn, ``m2_strictMonoOn, ``m1_continuousOn, ``m2_continuousOn,
      ``Phi_strictAntiOn, ``theorem1_slice, ``envelope, ``fcone_eq_integral, ``kprof_integral,
      ``Kslice_antitone, ``Kslice_le, ``bootstrap_lattice, ``corollary1, ``corollary1_q0,
      ``brunnSlices_singleton, ``polarFacetAveraging_zero] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
end InfoTheory.PaperProofs.LatticeQuantizerSliceCap
