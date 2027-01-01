import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Delsarte
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.RacahAndCdC
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ShadowAndFarkas
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CertDualAndCeiling
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.LegendreLaplace
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.TransversalResidue
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CompactTransfer
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step23Transfer
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step3BulkTransfer
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.Step3Final
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.AsymptoticTransfer
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.SmallDistancePhase
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ZeroFrequency
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.HankelParseval
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhaseReduction
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalCode
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalReduction
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.ShadowParity
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.CodeEnumerators
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.PhysicalTheorems
import InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBoundsSupport.MidPhaseCases

/-!
# Permutation-Invariant Quantum Codes: Length Bounds and Transversal Phase Gates

Guarded entry module for the Lean results of
`paper/permutation-invariant-quantum-length-bounds/main.tex`. The coverage ledger in
`paper/permutation-invariant-quantum-length-bounds/REVIEW.md` records the open obligations.

- **Theorem 1 (`thm:cdc` — Delsarte Bounds, Distance Reduction, and Carré-du-Champ):**
  - Part 1: `thm_cdc_part1_versionA`, `thm_cdc_part1_versionA_cor`, `thm_cdc_part1_versionB`
  - Part 2: `enumerators_d_le_n`, `thm_cdc_part2_distance_reduction`
  - Part 3: `thm_cdc_part3_krein_nonneg`, `thm_cdc_part3_krein_triangle`, `thm_cdc_part3_cdc_identity`
  - Part 4: `thm_cdc_part4_zero_tail`
- **Lemma 1 (`lem:cert_dual` — Certified Continuum Dual Test Function):**
  - Item 1: `HCont_zero`, `hCont_zero` (values of the integrals), `lem_cert_dual_item1`,
    `lem_cert_dual_item1_integrals`
  - Items 2–4: certified over 148 exact rational boxes in `code/verify_certificates.py` (`CertDualBoxes`)
- **Lemma 2 (`lem:elem_racah` — Elementary Racah-to-Legendre-to-Bessel Approximation):**
  - Part 1: `lem_elem_racah_part1`
  - Part 2: `legP_eq_laplace_integral`, `lem_elem_racah_part2`
- **Theorem 2 (`thm:asymptotic` — Unconditional Asymptotic Blocklength Lower Bound):**
  - `step1_discrete_cdc_zero_tail`, `step2_telescoping_tail`, `thm_asymptotic_compact_window`,
    `thm_asymptotic`; for codes on `n` qubits: `thm_asymptotic_cPI`
- **Corollary 1 (`cor:phase_asymp` — Universal Asymptotic Bound for Transversal Phase Gates):**
  - `cor_phase_asymp`; for codes on `n` qubits: `cor_phase_asymp_cPI`
- **Proposition 1 (`prop:ce_ceiling` — Cohn–Elkies Dual Ceiling):**
  - `hexA2_min_norm`, `prop_ce_ceiling`
- **Theorem 3 (`thm:shadow_farkas` — PI Shadow Inequalities and Exact Farkas Ladder):**
  - Part 1: `tauMap_mul`, `tauMap_psd`, `tauMap_symTensor`, `thm_shadow_part1_trace`,
    `thm_shadow_part1_positivity`, `thm_shadow_part1`, `thm_shadow_part1_code`
  - Part 2: `thm_shadow_part2_farkas_soundness`, `thm_shadow_part2_ladder` (279 exact rational
    Farkas certificates checked in `code/verify_certificates.py`)
- **Codes on `n` qubits (Section I and Section II):**
  - `IsPICode`: PI `((n, K, d))` codes by the Knill--Laflamme conditions; `ImplementsPhaseGate`
  - `IsPICode.enumerators`: enumerator and Racah--MacWilliams identities of a PI code, given a
    spherical-tensor basis of symmetric polynomials (`SphericalTensorTheory`, cited)
- **Lemma 3 (`lem:residue` — Transversal Phase-Gate Residue-Class Lower Bounds):**
  - Opening reduction and its converse: `hasPhasePICode_of_transversal`,
    `hasTransversalPICode_iff`, `nMinTransversal_eq`
  - `exists_alternating_support`, `lem_residue_part1_lower`, `lem_residue_part1_lagrange`,
    `lem_residue_part2_zero_overlap`, `lem_residue_part3_nonzero_overlap`
- **Theorem 4 (`thm:small_d` — Exact Small-Distance Optimality for Transversal Phase Gates):**
  - Part I (`d = 3`, all `m ≥ 2`): `exists_code_d3_m2`, `thm_small_d_d3_m2`, `exists_code_d3_m3`,
    `thm_small_d_d3_m3`, `thm_small_d_d3_ge4`
  - Part II (`d = 5`, all `m ≥ 2`): `thm_small_d_d5_ge6`, `thm_small_d_d5_m3_lower`,
    `thm_small_d_d5_m3_quartic_root`, `thm_small_d_d5_m4_reduction`, `thm_small_d_d5_m5_reduction`,
    `thm_small_d_d5_m2_reduction`, `thm_small_d_d5_m2_zero_overlap_ratios`,
    `thm_small_d_d5_m2_krawczyk_banach`, `thm_small_d_d5_m4_quad27`, `thm_small_d_d5_m5_quad33`,
    `no_shift_three_code`, `thm_small_d_d5_m4`, `thm_small_d_d5_m5`
  - For codes on `n` qubits: `thm_small_d_part1`, `thm_small_d_part2`
- **Corollary 2 (`cor:phase_conseq` — Dyadic Clifford Hierarchy, Non-Monotonicity, `S`-Gate Overhead):**
  - `cor_phase_conseq_d3`, `cor_phase_conseq_d5_ge6`; for codes on `n` qubits:
    `cor_phase_conseq_physical_d3`, `cor_phase_conseq_physical_d5`
-/

open Lean InfoTheory.PaperProofs.PermutationInvariantQuantumLengthBounds in
run_cmd do
  for result in [
      -- Theorem 1 (thm:cdc)
      ``thm_cdc_part1_versionA,
      ``thm_cdc_part1_versionA_cor,
      ``thm_cdc_part1_versionB,
      ``enumerators_d_le_n,
      ``thm_cdc_part2_distance_reduction,
      ``thm_cdc_part3_krein_nonneg,
      ``thm_cdc_part3_krein_triangle,
      ``thm_cdc_part3_cdc_identity,
      ``thm_cdc_part4_zero_tail,
      -- Lemma 1 (lem:cert_dual) & Proposition 1 (prop:ce_ceiling)
      ``lem_cert_dual_item1,
      ``hexA2_min_norm,
      ``prop_ce_ceiling,
      -- Lemma 2 (lem:elem_racah)
      ``lem_elem_racah_part1,
      ``legP_eq_laplace_integral,
      ``lem_elem_racah_part2,
      -- Theorem 2 (thm:asymptotic) & Corollary 1 (cor:phase_asymp)
      ``step1_discrete_cdc_zero_tail,
      ``step2_telescoping_tail,
      ``step2_discrete_tail_bound,
      ``step3_G0_conv,
      ``step3_G1_conv,
      ``step3_inner_ptwise,
      ``step3_unif_compact,
      ``compactWindowTransfer_HCont,
      ``thm_asymptotic_compact_window,
      ``thm_asymptotic,
      ``cor_phase_asymp,
      -- Theorem 3 (thm:shadow_farkas)
      ``tauMap_mul,
      ``tauMap_psd,
      ``thm_shadow_part1_positivity,
      ``thm_shadow_part2_farkas_soundness,
      ``thm_shadow_part2_ladder,
      -- Lemma 3 (lem:residue)
      ``exists_alternating_support,
      ``lem_residue_part1_lower,
      ``lem_residue_part1_lagrange,
      ``lem_residue_part2_zero_overlap,
      ``lem_residue_part3_nonzero_overlap,
      -- Theorem 4 (thm:small_d)
      ``exists_code_d3_m2,
      ``thm_small_d_d3_m2,
      ``exists_code_d3_m3,
      ``thm_small_d_d3_m3,
      ``thm_small_d_d3_ge4,
      ``thm_small_d_d5_ge6,
      ``thm_small_d_d5_m3_lower,
      ``thm_small_d_d5_m3_quartic_root,
      ``thm_small_d_d5_m4_reduction,
      ``thm_small_d_d5_m5_reduction,
      ``thm_small_d_d5_m2_reduction,
      ``thm_small_d_d5_m2_zero_overlap_ratios,
      ``thm_small_d_d5_m2_krawczyk_banach,
      ``thm_small_d_d5_m4_quad27,
      ``thm_small_d_d5_m5_quad33,
      ``exists_code_d5_m4,
      ``exists_code_d5_m5,
      ``exists_code_d5_m3,
      ``thm_small_d_d5_m3,
      -- Corollary 2 (cor:phase_conseq)
      ``cor_phase_conseq_d3,
      ``cor_phase_conseq_d5_ge6,
      -- Lemma 1, Item 1, for the integrals
      ``HCont_zero,
      ``hCont_zero,
      ``lem_cert_dual_item1_integrals,
      -- Theorem 3, Part 1, for tensors in the printed space V_L
      ``tauMap_symTensor,
      ``thm_shadow_part1_trace,
      ``thm_shadow_part1,
      ``thm_shadow_part1_code,
      -- Theorem 4, Case II-B
      ``no_shift_three_code,
      ``thm_small_d_d5_m4,
      ``thm_small_d_d5_m5,
      -- Codes on n qubits
      ``IsPICode.enumerators,
      ``hasPhasePICode_of_transversal,
      ``hasTransversalPICode_iff,
      ``nMinTransversal_eq,
      ``thm_small_d_part1,
      ``thm_small_d_part2,
      ``cor_phase_conseq_physical_d3,
      ``cor_phase_conseq_physical_d5,
      ``thm_asymptotic_cPI,
      ``cor_phase_asymp_cPI] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
