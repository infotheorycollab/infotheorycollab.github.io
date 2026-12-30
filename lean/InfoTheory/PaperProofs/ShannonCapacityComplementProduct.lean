import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Defs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.CitedInputs
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.MMatrix
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.MatrixLemma
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.Eberlein
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ArbitraryDPsd
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.HammingPrimalWitness
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BinaryDichotomy
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockFit
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BlockSharpScale
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExactTheta
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.RationalTheta
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.UniversalBarrier
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.BarrierFamilies
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ExplicitGaps
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.FullJohnsonLayers
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.HammingSharpness
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.ProjectiveDeletion
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.DeletionTheorem
import InfoTheory.PaperProofs.ShannonCapacityComplementProductSupport.AlonExact

/-!
# Sharp Lovász-Theta Barriers and Exact Complementary Capacities on Johnson and Hamming Schemes

Top-level entry point importing all support modules for the formalization of:
- **Lemma 1** (`lem:binary-dichotomy`): `binary_dichotomy`
- **Lemma 2** (`lem:arbitrary-D-psd`): `arbitrary_D_psd_certificate_complete`
- **Theorem 1** (`thm:universal-barrier`): `universal_barrier_families`
- **Lemma 3** (`lem:m-matrix`): `m_matrix_perturbation_complete`,
  `m_matrix_perturbation_transpose_complete`
- **Lemma 4** (`lem:eberlein-bounds`): `eberlein_subdiagonal`, `eberlein_diagonal`, `eberlein_superdiagonal`
- **Theorem 2** (`thm:exact-theta`): `exact_lovasz_theta_rational_modIntGraph`
- **Theorem 3** (`thm:explicit-gaps`): `explicit_gap_all_N_with_ratios`,
  `explicit_gap_fixed_field_with_ratio`, `explicit_gap_binary_ratio`,
  `explicit_gap_full_johnson_sequence`, `explicit_gap_fixed_field_sharp_subsequence`,
  `explicit_gap_hamming`, and `hamming_johnson_log_theta_transfer`
- **Theorem 4** (`thm:proj-deletion`): `projective_clique_union_deletion_complete`,
  `uniform_deletion_barrier_complete`
- **Theorem 5** (`thm:alon-exact`): `alon_canonical_exact`
- **Theorem 6** (`thm:block-fit`): `intersection_invariant_block_rank_normalized`,
  `block_fitting_pair_lower_bound`, `sharp_block_rank_infima`,
  `sharp_block_rank_infima_log_product`, and `exists_sharp_prime_sequence`
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.ShannonCapacityComplementProduct
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : ℕ := 0
  for (name, info) in env.constants.toList do
    if namespaceName.isPrefixOf name && info.isTheorem then
      let extra := (← Lean.collectAxioms name).filter (!allowed.contains ·)
      unless extra.isEmpty do
        throwError "{name} depends on disallowed axioms: {extra}"
      checked := checked + 1
  if checked == 0 then
    throwError "The axiom guard found no theorems."
  logInfo m!"Axiom guard passed for {checked} theorems."
