import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.NonVacuity
import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.Probabilistic
import InfoTheory.PaperProofs.KneserGraphSplittingDeficitSupport.ExactFamilyGeneral

/-!
# Graph-entropy splitting deficit of Kneser graphs

Lean companion of the manuscript "Exact Graph-Entropy Splitting Deficit of Kneser Graphs
Beyond the Triangle-Free Range".
`D_G(P) = H(G,P) + H(Ḡ,P) - H(P)` (`deficitAt`), `Δ(G) = sup_P D_G(P)` (`splittingDeficit`),
and `imp(G) = max {x · y : x ∈ QSTAB(G), y ∈ QSTAB(Ḡ)}` (`impRatio`).

## Ledger (manuscript statement ↦ Lean)

* Proposition 1(1) — cited: `CKLMSPacking` (CKLMS 1990).
* Proposition 1(2) — cited: `SimonyiImperfectionIdentity` (Simonyi 2001; Gerke–McDiarmid 2001);
  consequences `splittingDeficit_eq`, `two_rpow_splittingDeficit`, `splittingDeficit_compl`.
* Proposition 1(3) — `impRatio_le_of_embedding`, `splittingDeficit_le_of_embedding`.
* Proposition 1(4) — `log2_card_div_le_kornerGraphEntropy`, `uniform_deficit_ge`,
  `uniform_bound_chain`, `kornerGraphEntropy_uniform_of_transitive`, `card_div_le_impRatio`.
* Proposition 2 — `baseline_triangle_free`, `baseline_k2`, `baseline_deficit`
  (given cited `GMFractionalBound`, `GMLineGraph`).
* Proposition 3 (known upper bound) — `known_upper` (given cited `GMFractionalBound`);
  the star-relaxation term is `impRatio_kneser_le` with `dot_le_fks`.
* Proposition 4 (uniform law) — `uniform_deficit_eq`, `uniform_deficit_eq_zero_iff`,
  `uniform_deficit_lt`, `log2_three_halves_lt`, `uniform_deficit_sup`
  (given cited `CKLMSPackingAll`).
* Lemma 1 — `rankLiftEmbedding`, `impRatio_le_of_lift`, `two_mul_le_of_lift`.
* Theorem 1 (exact value for `k ≥ 4`, `3k < n ≤ 7k/2 - 1`) — `exact_range`,
  `exact_range_deficit`; parametrized form `exact_3kc`, `exact_3kc_deficit`
  (`n = 3k + c`, `c ≥ 1`, `k ≥ 2c + 2`); ingredients `famSc_card`,
  `famSc_translate_injective`, `famSc_clique_le`, `famSc_indep_le`,
  `allowedC_of_mem_diffSet`, `mem_diffSet_of_allowedC`, `card_le_of_allowedC`,
  `card_le_of_goodGaps`, `card_le_of_injOn_Icc`.  The `c = 1` case `exact_3k1` (with its own
  proof) and the lifts `exact_lift`, `exact_3kc_lift` are retained; they are special cases.
* Corollary 1 — `exact_3k_mult4` (the values `α ≤ 4`, `ω ≤ 2` of the `ℤ₁₂` witness are
  certified by exact finite computation and enter as hypotheses).
* Theorem 2 — `prob_lower_bound`, `prob_lower_bound_deficit` (given cited `FriezeReedCover`,
  `BollobasChromatic`, `MatulaIndependence`); deterministic core
  `impRatio_kneser_ge_of_cover`, `prunedEmbedding`, `half_le_card_survivors`.
* Theorem 3 — `conormalEmbedding`, `conormal_lower_bound`,
  `indepNumber_strongPower_le_theta_pow`.
* Corollary 2 — `c5_poly`, `paley_poly`, `explicit_poly_deficit`, `c5_exponent_gt`,
  `paley_exponent_gt`, `c5_rate_identity`, `paley_rate_identity`, `explicit_families_s`.
* Theorem 4 — `paley_lift` (complete), `kg40_lift`, `kg41_lift`, `cyclic_witness_bound`,
  `circulant_lower_bound`, `translates_injective`, colourings `col*_valid`,
  `chromatic_lower_of_alpha`; the values of `α`, `ω` of the cyclic witnesses are certified
  by exact finite computation and enter as hypotheses.  The exact rows `KG(13,4)` and
  `KG(16,5)` are `exact_range` (or `exact_3k1`) at `k = 4, 5`; `KG(12,4)` is `exact_3k_mult4` at `q = 1`.
* Appendix A — `fks_local_ratio`.
* Sanity instances of the cited inputs — `cklms_instance`, `simonyi_instance`,
  `gmFractional_instance`, `gmLineGraph_instance`, `randomGraph_events_instance`.
* Retained but not stated in the manuscript (dominated by Proposition 3): the threshold
  bounds `two_rpow_deficit_kneser_le`, `kneserUpper_lt_s`, `kneserUpper_le_item2`,
  `kneserUpper_le_item3`, `item3_saving`, `dot_le_threshold`.
-/

open Lean InfoTheory.PaperProofs.KneserGraphSplittingDeficit in
run_cmd do
  for result in [
      -- Proposition 1
      ``impRatio_le_of_embedding, ``splittingDeficit_le_of_embedding, ``splittingDeficit_eq,
      ``two_rpow_splittingDeficit, ``splittingDeficit_compl, ``impRatio_compl,
      ``log2_card_div_le_kornerGraphEntropy, ``kornerGraphEntropy_uniform_of_transitive,
      ``uniform_deficit_ge, ``uniform_bound_chain, ``card_div_le_impRatio,
      -- Proposition 2
      ``baseline_triangle_free, ``baseline_k2, ``baseline_deficit, ``lineGraphIso,
      ``fractionalChromatic_kneser, ``impRatio_c5_ge,
      -- Proposition 4 (uniform law)
      ``uniform_deficit_eq, ``uniform_ratio_bounds, ``uniform_deficit_eq_zero_iff,
      ``uniform_deficit_lt, ``log2_three_halves_lt, ``uniform_deficit_sup,
      ``indepNumber_kneser, ``indepNumber_kneser_compl,
      -- Proposition 3 and retained threshold bounds
      ``sum_le_div, ``sum_meet_le, ``dot_le_fks, ``dot_le_threshold, ``impRatio_kneser_le,
      ``kneserUpper_lt_s, ``kneserUpper_le_item2, ``kneserUpper_le_item3, ``item3_saving,
      ``two_rpow_deficit_kneser_le,
      -- Appendix A
      ``fks_local_ratio, ``card_le_tight, ``exists_extreme_maximizer,
      -- Theorem 2 (probabilistic)
      ``exists_good_graph, ``prob_lower_bound, ``prob_lower_bound_deficit,
      ``impRatio_kneser_ge_of_cover, ``prunedEmbedding, ``half_le_card_survivors,
      ``graphProb_and, ``graphProb_compl, ``matulaAlpha0_le,
      -- Theorem 3 (co-normal)
      ``conormalEmbedding, ``conormal_lower_bound, ``indepNumber_strongPower_le_theta_pow,
      ``card_le_of_conormal_indep, ``card_le_of_conormal_clique,
      -- Corollary 2
      ``c5_poly, ``paley_poly, ``explicit_poly_deficit, ``c5_exponent_gt, ``paley_exponent_gt,
      ``c5_rate_identity, ``paley_rate_identity, ``explicit_families_s,
      ``indepNumber_paleyNR_le, ``lovaszTheta_paleyNR_compl, ``paleyRep_adj,
      -- Lemma 1
      ``rankLiftEmbedding, ``impRatio_le_of_lift, ``two_mul_le_of_lift,
      -- Theorem 4 (finite witnesses)
      ``paley_lift, ``kg40_lift, ``kg41_lift, ``cyclic_witness_bound, ``circulant_lower_bound,
      ``circulantEmbedding, ``translates_injective, ``col19_valid, ``col21_valid,
      ``col31_valid, ``col40_valid, ``col41_valid, ``colPaley_valid,
      ``chromatic_lower_of_alpha, ``paleyNR_clique_le,
      -- Theorem 1, Corollary 1, Proposition 3
      ``exact_range, ``exact_range_deficit, ``exact_3kc, ``exact_3kc_deficit, ``exact_3kc_lift,
      ``exact_3kc_one, ``card_le_of_goodGaps, ``card_le_of_injOn_Icc, ``card_le_of_allowedC,
      ``famSc_card, ``famSc_translate_injective, ``famSc_indep_le, ``famSc_clique_le,
      ``allowedC_of_mem_diffSet, ``mem_diffSet_of_allowedC,
      ``known_upper, ``exact_3k1, ``exact_3k1_deficit, ``exact_lift, ``exact_3k_mult4,
      ``card_le_of_int_gaps, ``card_le_of_allowed, ``famS_card, ``famS_translate_injective,
      ``famS_indep_le, ``famS_clique_le, ``allowed_of_mem_diffSet, ``mem_diffSet_of_allowed,
      -- Sanity instances
      ``cklms_instance, ``simonyi_instance, ``gmFractional_instance, ``gmLineGraph_instance,
      ``randomGraph_events_instance] do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

/-! Second guard: every theorem declared in this paper's namespace (including all helper lemmas
of the support modules) uses only the three standard axioms. -/
open Lean in
run_cmd do
  let env ← getEnv
  let pre := `InfoTheory.PaperProofs.KneserGraphSplittingDeficit
  let mut nThm : Nat := 0
  for (name, info) in env.constants.map₁.toList do
    if pre.isPrefixOf name then
      if let .thmInfo _ := info then
        nThm := nThm + 1
        let axioms ← collectAxioms name
        let extra := axioms.filter fun ax =>
          !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
        unless extra.isEmpty do
          throwError "{name} depends on disallowed axioms: {extra}"
  if nThm < 100 then
    throwError "namespace sweep found only {nThm} theorems"
  logInfo m!"axiom sweep passed for {nThm} theorems"
