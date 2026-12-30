import InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTestingSupport.Classify

/-!
# Global optimality of pairwise testing on `[1 - 1/√2, (3 - √5)/2]`

Entry module. Costs are unnormalized: `cost p S τ = Σ_{x ∈ S} P(x) · depth τ x`.

* Model (`Support/Model.lean`, `Support/Theorem1.lean`): decision trees `Tree` with arbitrary
  (overlapping) OR pools, zero-error identification `Identifies`, randomized procedures as
  distributions `μ : PMF (Tree n)` with `ZeroError μ`, expected cost `expCost`, and the optimum
  `Tstar p n` over all randomized zero-error procedures.
* Lemma 1 (potential lower bound at every closed support): `lemma1`, `lemma1_val`.
* Lemma 2 (sharp bound in block-product states): `lemma2_val`; strictness for `j = 1`:
  `lemma2_strict`.
* Lemma 3 (interval arithmetic): the explicit hypothesis `NumericCert` (the 44/43 script checks on
  the five rows of Table IV), which yields the hypotheses of Lemmas 1–2 at every `p ∈ [R, U]`
  (`exists_L2Hyp`). It is NUMERIC: certified by the interval script, not proved in Lean.
* Theorem 1: the value `thm1_value` (`T_n^* = P_n`), the limit `thm1_limit`, the entropy gap
  `thm1_gap`, the sharp interval `thm1_iff` / `thm1_iff_randomized`, the classification of optimal
  trees `thm1_classification` and of optimal randomized procedures
  `thm1_classification_randomized`, and optimality of randomized procedures `thm1_randomized`.
* Equations: (rec) `Pn_rec`, (triple) `triTree_gap`, `P2_gap`, (creation) `creation`,
  (pass) `L2Hyp.F_pass`, (tie) `L2Hyp.tie_identity`; the pairwise tree `pwTree_identifies`,
  `pwTree_cost`; the root `root_bound`.
-/

open InfoTheory.PaperProofs.UnrestrictedPairwiseGroupTesting in
run_cmd do
  let env ← Lean.getEnv
  for result in #[
      ``lemma1, ``lemma1_val, ``local_step, ``touched_step,
      ``lemma2_val, ``lemma2_step, ``isPS_univ, ``lemma2_strict, ``lemma2_sharp_step,
      ``tight_of_good, ``good_of_tight,
      ``creation, ``binEntropy_creation, ``binEntropy_triple, ``L2Hyp.tie_identity,
      ``L2Hyp.F_pass, ``L2Hyp.F_triple, ``F_create, ``L2Hyp.F_pairres,
      ``HZ_split, ``identifies_iff_transcript, ``cost_eq_sum_depth,
      ``root_bound, ``Pn_rec, ``Pn_zero, ``Pn_one, ``pwTree_identifies, ``pwTree_cost,
      ``triTree_identifies, ``indTree2_identifies, ``triTree_gap, ``triTree_cost', ``P2_gap,
      ``L2Hyp_of_checks, ``exists_L2Hyp, ``Bc_script,
      ``Tstar_eq, ``expCost_eq_iff, ``le_expCost, ``expCost_pure,
      ``thm1_lower, ``thm1_value, ``thm1_randomized, ``thm1_limit, ``thm1_gap,
      ``thm1_iff, ``thm1_iff_randomized, ``thm1_classification,
      ``thm1_classification_randomized] do
    unless env.contains result do
      throwError "missing declaration {result}"
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
