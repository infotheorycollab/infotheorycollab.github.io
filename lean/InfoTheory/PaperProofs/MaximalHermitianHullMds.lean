import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Limit
import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.SpaceLimit
import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Coset
import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Classes
import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Collapse
import InfoTheory.PaperProofs.MaximalHermitianHullMdsSupport.Adjacent
import Lean.Util.CollectAxioms

/-!
# Hermitian hulls of projective GRS codes

* Theorem 4 uses space_lower, space_interval, space_exact, space_limit,
  and trace_complement. Indices c,b represent the subspace index and size.
* Theorem 5 uses LinearCode.shorten_puncture and Elliptic.elliptic_cosets.
  The latter takes the classical elliptic subset-sum criterion and lift
  of torsion translations as explicit hypotheses.
* Theorem 6 uses Relative.full_obstruction, Relative.schur_criterion and
  Relative.boundary with the ordered pair (A,B) of the statement.
  Relative.class_best reduces the two-class optimum to this ordered
  problem after Galois duality (galois_mem, galois_mds, galois_grs).
  The projective supports are functions into Option F, with none at infinity.
  Degree bounds a,b in rational_map, rigid, dual_rigid, equal_grs and
  adjacent are one less than the respective dimensions. collapse,
  dual_collapse, nine_three and small_failure give the permutation bounds.
  The Q=19 finite example uses the accompanying computation.
* Lemma 1 is rank_one. It uses rank_necessary with no hypothesis that
  the rank-one diagonal be supported on the constant polynomial.
* Theorem 3 and Corollary 2 use transition, threshold, full_symmetry,
  band_two and complete_band. Proposition 2 is Twin.e_zero.
* Lemma 2 uses message dimension t+1 and normalized support. See ofGRS,
  Data.code_hull, Data.characterization, Data.omitted, Data.phi_add,
  Data.phi_smul, Data.phi_inj and Data.subfull.
* Lemma 3 uses Data.product_lt, Data.digit_coeff and Data.digit_degree.
* Lemma 4 uses hermitian_iff, degree_q_roots and degree_succ_roots.
* Theorem 2 and Corollary 1 use multiplier_exists, exceptional_exists,
  exact_band, inverse_lower, inverse_explicit, half_rate and full_limit.
  The finite clique at (7,50,21) uses the separate Python certificate.
* Theorem 1 uses Data.word_dim, Data.shorter, Data.longer, Data.modular_short,
  Data.modular_long, Data.quadratic, Data.hyperbolic and Data.short, with
  Clique.hyperbolic and strict_error for the intermediate floor estimate.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.MaximalHermitianHullMds
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && (info matches .thmInfo _) then
      let axioms ← Lean.collectAxioms name
      let extra := axioms.filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "No Hermitian hull theorems found."
  logInfo m!"Hermitian hull axiom guard passed for {checked} theorems."
