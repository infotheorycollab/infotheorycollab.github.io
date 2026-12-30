import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Defs
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CitedInputs
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Prelim
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CentralProfile
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.DerivedAndBN
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.UnitSpan
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.AffineAndAbByCyc
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.AffineLimit
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.Frobenius
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.CommutatorCover
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.TwoEngel
import InfoTheory.PaperProofs.IngletonOddOrderGroupsSupport.TwoEngelMain

/-!
# Obstructions to Group-Characterizable Violations of the Ingleton Inequality in Odd-Order and `p`-Groups

Top-level Lean 4 verification entry point for all 16 numbered results
(Theorems 1–8, Proposition 1, Corollary 1, and Lemmas 1–6) in
`paper/ingleton-odd-order-groups/main.tex`:

- **Lemma 1** (`lem:basic`): `lem_basic_1`, `lem_basic_2`, `lem_basic_3`, `lem_basic_4` (`Prelim.lean`)
- **Lemma 2** (`lem:quotient`): `lem_quotient`, `lem_quotient_violator`, `lem_quotient_commutator_not_le`,
  `lem_quotient_core_free`, `lem_quotient_inf_center_eq_bot` (`Prelim.lean`)
- **Lemma 3** (`lem:minimal`): `lem_minimal_1`, `lem_minimal_2`, `lem_minimal_3` (`Prelim.lean`)
- **Theorem 1** (`thm:unit-span`): `thm_unit_span` (`UnitSpan.lean`)
- **Corollary 1** (`cor:cocycle`): `cor_cocycle` (`UnitSpan.lean`)
- **Theorem 2** (`thm:affine`): `thm_affine_a`, `thm_affine_b`, `thm_affine_c`, `thm_affine_c_23`
  (`AffineAndAbByCyc.lean`), and `affine_ratio_density`, `affine_ratio_tendsto_two` (`AffineLimit.lean`)
- **Theorem 3** (`thm:ab-by-cyc`): `thm_ab_by_cyc_a`, `thm_ab_by_cyc_b` (`AffineAndAbByCyc.lean`)
- **Lemma 4** (`lem:frob-sum`): `lem_frob_sum` (`Frobenius.lean`)
- **Theorem 4** (`thm:frobenius`): `thm_frobenius` (`Frobenius.lean`)
- **Theorem 5** (`thm:derived-action`): `thm_derived_action`, `thm_derived_action_a`,
  `thm_derived_action_b`, `thm_derived_action_wreath`, `thm_derived_action_c`, `thm_derived_action_d`,
  `thm_derived_action_d_index` (`DerivedAndBN.lean`)
- **Proposition 1** (`prop:bn`): `prop_bn_ratio`, `prop_bn_a`, `prop_bn_b` (`DerivedAndBN.lean`)
- **Theorem 6** (`thm:central-profile`): `thm_central_profile` (`CentralProfile.lean`)
- **Lemma 5** (`lem:cover`): `lem_cover` (`CommutatorCover.lean`)
- **Lemma 6** (`lem:3gen`): `lem_3gen` (`CommutatorCover.lean`)
- **Theorem 7** (`thm:commutator-cover`): `thm_commutator_cover_a`, `thm_commutator_cover_b`,
  `thm_commutator_cover_b_equiv`, `thm_commutator_cover_c`, `thm_commutator_cover_c_nilpotent`,
  `thm_commutator_cover_c_prod_abelian`, `thm_commutator_cover_d` (`CommutatorCover.lean`)
- **Theorem 8** (`thm:2engel`): `exp_three_isTwoEngel`, `hopkins_levi_odd`,
  `nagata_gorenstein_of_sym_trilinear`, `greenMacaulay_bound_20_16` (`TwoEngel.lean`), and
  `thm_2engel_a`, `exists_min_2engel_3group_section`, `thm_2engel_b`, `thm_2engel_b_exp3`,
  `thm_2engel_c`, `thm_2engel_c_exp3` (`TwoEngelMain.lean`)

Cited published literature theorems (`PaajanenInput` for Paajanen 2014 Cor. 2.13,
and `GreenMacaulayInput` for Green 1989 Thm. 1 / Macaulay 1927 / Bruns–Herzog Thm. 4.2.10)
are passed as explicit hypothesis structures (`CitedInputs.lean`). The same module verifies
the class-less-than-two case, a model of the graded laws, the exclusion of the spurious
Hilbert function `(1, 2, 1, 2, 1)`, and the admissible numerical witness `(20, 16, 10)`.
Hopkins–Levi in odd order (`hopkins_levi_odd`) is proved directly in Lean.
-/

open Lean in
run_cmd do
  for result in #[
      -- Non-vacuity of cited published-literature hypothesis structures
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.paajanen_nonvacuous_p2,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.greenMacaulay_satisfiable_20_16,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.standardGradedArtinianGorenstein4_nonempty_1_1,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.not_nonempty_standardGradedArtinianGorenstein4_2_1,
      -- Lemma 1 (lem:basic)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_basic_1,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_basic_2,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_basic_3,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_basic_4,
      -- Lemma 2 (lem:quotient)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_quotient,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_quotient_violator,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_quotient_commutator_not_le,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_quotient_core_free,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_quotient_inf_center_eq_bot,
      -- Lemma 3 (lem:minimal)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_minimal_1,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_minimal_2,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_minimal_3,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.groupSatisfiesIngleton_of_nilpotent_sylow,
      -- Theorem 1 (thm:unit-span) and Corollary 1 (cor:cocycle)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_unit_span,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.cor_cocycle,
      -- Theorem 2 (thm:affine)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_affine_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_affine_b,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_affine_c,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_affine_c_23,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.affine_complement_hypotheses,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.affine_multiplier_fixed_point_free,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.affine_ratio_density,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.affine_ratio_tendsto_two,
      -- Theorem 3 (thm:ab-by-cyc)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_ab_by_cyc_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_ab_by_cyc_b,
      -- Lemma 4 (lem:frob-sum) and Theorem 4 (thm:frobenius)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_frob_sum,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_frobenius,
      -- Theorem 5 (thm:derived-action)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_b,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_wreath,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_c,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_d,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_derived_action_d_index,
      -- Proposition 1 (prop:bn)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.prop_bn_ratio,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.prop_bn_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.prop_bn_b,
      -- Theorem 6 (thm:central-profile)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_central_profile,
      -- Lemma 5 (lem:cover), Lemma 6 (lem:3gen), and Theorem 7 (thm:commutator-cover)
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_cover,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.lem_3gen,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_b,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_b_equiv,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_c,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_c_nilpotent,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_c_prod_abelian,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_commutator_cover_d,
      -- Theorem 8 (thm:2engel) and self-contained Hopkins–Levi / Gorenstein / Green–Macaulay helpers
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.exp_three_isTwoEngel,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.hopkins_levi_odd,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.nagata_gorenstein_of_sym_trilinear,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.greenMacaulay_bound_20_16,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_2engel_a,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.exists_min_2engel_3group_section,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_2engel_b,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_2engel_b_exp3,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_2engel_c,
      ``InfoTheory.PaperProofs.IngletonOddOrderGroups.thm_2engel_c_exp3] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
