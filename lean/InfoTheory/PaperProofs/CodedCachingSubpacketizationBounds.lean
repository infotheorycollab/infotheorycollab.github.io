import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Defs
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Duality
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.AnalyticLemmas
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.Laplacian
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.AsymptoticConverse
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.FiniteQuarter
import InfoTheory.PaperProofs.CodedCachingSubpacketizationBoundsSupport.ModularBinning

/-! # Sharp Phase Transitions and Exact Subpacketization Bounds for Coded Caching PDAs

Entry module for the full Lean 4 formalization of `coded-caching-subpacketization-bounds`.

## Paper-to-Lean Map
- **Theorem 1** (`thm:duality`): `theorem_duality_a`, `theorem_duality_b_bipartite`,
  `theorem_duality_b_general`, `theorem_duality_c` (`Duality.lean`)
- **Lemma 1** (`lem:identity`): `lemma_identity` (`AsymptoticConverse.lean`)
- **Lemma 2** (`lem:mismatch`): `lemma_mismatch` (`AsymptoticConverse.lean`)
- **Theorem 2** (`thm:asymp-converse`): `theorem_asymp_converse_a`,
  `theorem_asymp_converse_b_infeasible`, `theorem_asymp_converse_b_boundary`,
  `theorem_asymp_converse_b_c0`, `theorem_asymp_converse_b_Rman` (`AsymptoticConverse.lean`)
- **Lemma 3** (`lem:spin`): `sum_spinF_eq`, `sum_dirichlet_spinF`, `K_mul_rhoQuarter`,
  `rhoQuarter_mem_Ioo`, `condEntropy_deriv_ge_phi` (`FiniteQuarter.lean`)
- **Theorem 3** (`thm:finite-quarter`): `theorem_finite_quarter` (`FiniteQuarter.lean`)
- **Corollary 1** (`cor:fhs`): `corollary_fhs_bipartite`, `corollary_fhs_general`,
  `corollary_fhs_hypercube_equality` (`FiniteQuarter.lean`)
- **Corollary 2** (`cor:exact-half`): `corollary_exact_half_even`, `corollary_exact_half_odd`
  (`FiniteQuarter.lean`)
- **Theorem 4** (`thm:modbin`): `theorem_modbin` (`ModularBinning.lean`)
- **Corollary 3** (`cor:phase`): `corollary_phase_transition` (`ModularBinning.lean`)
- **Proposition 1** (`prop:interior`): `proposition_interior_lb`, `proposition_interior_omega`
  (`Duality.lean`)
- **Lemma 5** (`lem:app-pos`): `lemma_app_pos` (`AsymptoticConverse.lean`)
- **Lemma 6** (`lem:app-psi`): `psi_anti`, `hasDerivAt_Fr`, `integral_Fr_deriv`
  (`AnalyticLemmas.lean`)
- **Lemma 7** (`lem:app-finite`): `lemma_app_finite_a`, `strictConvexOn_phi`,
  `lemma_app_finite_b`, `integral_phi_exp`, `integral_t_exp_phiDeriv`, `lemma_app_finite_d`
  (`AnalyticLemmas.lean`)
-/

namespace InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds

run_cmd do
  let mainResults : Array Lean.Name := #[
    -- Theorem 1 (thm:duality)
    ``theorem_duality_a,
    ``theorem_duality_b_bipartite,
    ``theorem_duality_b_general,
    ``theorem_duality_c,
    -- Lemma 1 (lem:identity)
    ``lemma_identity,
    -- Lemma 2 (lem:mismatch)
    ``lemma_mismatch,
    -- Theorem 2 (thm:asymp-converse)
    ``theorem_asymp_converse_a,
    ``theorem_asymp_converse_b_infeasible,
    ``theorem_asymp_converse_b_boundary,
    ``theorem_asymp_converse_b_c0,
    ``theorem_asymp_converse_b_Rman,
    -- Lemma 3 (lem:spin)
    ``sum_spinF_eq,
    ``sum_dirichlet_spinF,
    ``K_mul_rhoQuarter,
    ``rhoQuarter_mem_Ioo,
    ``condEntropy_deriv_ge_phi,
    -- Theorem 3 (thm:finite-quarter)
    ``theorem_finite_quarter,
    -- Corollary 1 (cor:fhs)
    ``corollary_fhs_bipartite,
    ``corollary_fhs_general,
    ``corollary_fhs_hypercube_equality,
    -- Corollary 2 (cor:exact-half)
    ``corollary_exact_half_even,
    ``corollary_exact_half_odd,
    -- Theorem 4 (thm:modbin)
    ``theorem_modbin,
    -- Corollary 3 (cor:phase)
    ``corollary_phase_transition,
    -- Proposition 1 (prop:interior)
    ``proposition_interior_lb,
    ``proposition_interior_omega,
    -- Lemma 5 (lem:app-pos)
    ``lemma_app_pos,
    -- Lemma 6 (lem:app-psi)
    ``psi_anti,
    ``hasDerivAt_Fr,
    ``integral_Fr_deriv,
    -- Lemma 7 (lem:app-finite)
    ``lemma_app_finite_a,
    ``strictConvexOn_phi,
    ``lemma_app_finite_b,
    ``integral_phi_exp,
    ``integral_t_exp_phiDeriv,
    ``lemma_app_finite_d
  ]
  for result in mainResults do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.CodedCachingSubpacketizationBounds
