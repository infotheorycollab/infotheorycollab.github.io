import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Defs
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Energy
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Scalar
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Fourier
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Peak
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Inverse
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.InverseMain
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.InverseCor
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Hierarchy
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Deletion
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Constructions
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CyclicHalf
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Finite
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CliffCore
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Cliff
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.CitedInputs
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Asymptotics
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.SingleClass
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.Sharp
import InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBoundsSupport.MinOrder

/-!
# Syndrome bounds for two-asymmetric-error-correcting codes: paper results

Entry module. Each paper statement is matched by the theorem listed below; the `run_cmd` guard
checks that all of them depend only on `propext`, `Classical.choice` and `Quot.sound`.

* Lemma 1(1)-(2): `lemma1_valid_iff`, `lemma1_all_valid_iff`, `admissible_iff_no_collision`.
* Lemma 2(1)-(2): `lemma2_energy`, `lemma2_group_order`.
* Theorem 1(1): `thm1_peak`.  Theorem 1(2): finite parts `invCount_odd`, `invCount_cyclic`,
  `thm1_constructions`; asymptotics `thm1_upper_asymp` (`λ = 1`) and `thm1_lower_asymp`
  (hypothesis `ShortIntervalPrimes`).  Theorem 1(3): explicit form `thm1_general`; asymptotics
  `thm1_upper_asymp` (`λ = 2`) and `thm1_coset_asymp`.
* Theorem 2(1): `thm2_inverse`, exponential form `thm2_exponential`.
  Theorem 2(2): `Sharp.thm2_sharpness`.
* Theorem 3(1): `thm3_twoK`.  Theorem 3(2): `thm3_minOrder_finite`, `thm3_minOrder_asymp`
  (hypothesis `ShortIntervalPrimes`).  Theorem 3(3): `thm3_hierarchy`, `doubleCard_eq_one_iff`.
* Theorem 4(1): `thm4_deletion`, `exists_maximal_extension`, bootstrap `thm4_bootstrap`.
  Theorem 4(2): `thm4_cliff` (explicit large-`n` form `cliff_large`).
  Theorem 4(3): `thm4_equivalence`, `thm4_exact_cyc_odd` (hypothesis `ShortIntervalPrimes`),
  `preparata_separation` (hypothesis `PreparataCodes`).
* Theorem 5: finite `p` `CyclicHalf.thm5_finite`; asymptotic `thm5_asymptotic` (hypothesis
  `BMOR_theta_4_1`).
* Proposition 1(1)-(2): `prop1_part1`, `prop1_part2` (`aa63_le` gives `A_a(6,3) ≤ 4`).
* Appendix Lemma 3: `lemma3`; Lemma 4: `lemma4_explicit`, `lemma4_seven_eighths`.

Cited published inputs (`Support/CitedInputs.lean`) enter only as explicit hypotheses:
`ShortIntervalPrimes` (instance `ε = 1`: `shortIntervalPrimes_one`), `BMOR_theta_4_1`, and
`PreparataCodes` (instance `k = 2`, the Nordstrom–Robinson code: `preparataCodes_two`).
-/

open InfoTheory.PaperProofs.AsymmetricErrorCodeSyndromeBounds in
run_cmd do
  let env ← Lean.getEnv
  for result in #[
      -- Lemma 1
      ``lemma1_valid_iff, ``lemma1_all_valid_iff, ``admissible_iff_no_collision,
      -- Lemma 2
      ``lemma2_energy, ``lemma2_group_order,
      -- Theorem 1
      ``thm1_peak, ``invCount_odd, ``invCount_cyclic, ``thm1_constructions,
      ``parab_admissible, ``expLab_admissible, ``exists_large_fiber,
      ``thm1_general, ``invCount_le_cosetMax,
      -- Theorem 2(1)
      ``thm2_inverse, ``thm2_exponential, ``coset_approx, ``small_doubling,
      ``cosetMass_le_half, ``card_perpK_mul, ``parseval_F, ``mu_inversion,
      -- Theorem 3(1), 3(3)
      ``thm3_twoK, ``thm3_hierarchy, ``doubleCard_eq_one_iff, ``inv_card_K_le,
      -- Theorem 4(1)
      ``thm4_deletion, ``exists_maximal_extension, ``admissible_of_maximal,
      -- Theorem 5 (finite p)
      ``CyclicHalf.thm5_finite, ``CyclicHalf.collision_class, ``CyclicHalf.odd_class_valid,
      ``CyclicHalf.exists_good,
      -- Proposition 1
      ``prop1_part1, ``prop1_part2, ``aa63_le, ``Admissible.card_ge,
      -- Appendix
      ``lemma3, ``lemma3_sq, ``lemma4_explicit, ``lemma4_seven_eighths,
      -- Theorem 1(2)-(3) asymptotics
      ``thm1_upper_asymp, ``thm1_lower_asymp, ``thm1_coset_asymp, ``adm_upper, ``valid_upper,
      -- Theorem 2(2)
      ``Sharp.thm2_sharpness,
      -- Theorem 3(2)
      ``thm3_minOrder_finite, ``thm3_minOrder_asymp, ``minOrder_le_card_genSet,
      -- Theorem 4(1) bootstrap, 4(2), 4(3)
      ``thm4_bootstrap, ``thm4_cliff, ``cliff_large, ``adm_dichotomy, ``mu_le_half_of_outside,
      ``thm4_equivalence, ``thm4_exact_cyc_odd, ``preparata_separation,
      -- Theorem 5 asymptotic
      ``thm5_asymptotic,
      -- cited inputs: instances and derived consequences
      ``shortIntervalPrimes_one, ``preparataCodes_two, ``bmor_short] do
    unless env.contains result do
      throwError "missing declaration {result}"
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
