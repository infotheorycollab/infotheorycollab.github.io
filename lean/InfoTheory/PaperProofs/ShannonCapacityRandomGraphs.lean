import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.AllK
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Blocklength
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.Barrier
import InfoTheory.PaperProofs.ShannonCapacityRandomGraphsSupport.SquareMain

/-!
# Zero-error codes over random graphs: finite blocklength

Entry module. `Whp p Q` means that the `G(n,p)`-probability of `Q n`, under Mathlib's
`SimpleGraph.binomialRandom`, tends to one. Strong powers and independence numbers are the Core
definitions `InfoTheory.strongPower` and `InfoTheory.indepNumber`. No published theorem is
assumed: every result below is proved from Mathlib.

* Lemma 1: `janson_array`, `excl_whp`
* Lemma 2: `dens_whp`, `exists_clique`, `l2_mass`
* Theorem 1: `all_length_bound`, `all_length_bound_half`
* Corollary 1: `min_blocklength`, `short_blocklength`, `sub_sqrt_window`, `min_blocklength_half`
* Theorem 2: `rs_barrier`, `barrier_ratio_tendsto`, `clique_whp`
* Lemma 3: `rect_whp`
* Proposition 1: `clique_partition_whp`
* Lemma 4: `trim_whp`
* Theorem 3: `square_asymptotic`, `square_ratio`, `square_stability`
* Corollary 2: `codim_two`
* First-order value of `α(G(n,1/2))`: `indep_whp`, `indep_lower_whp`
-/

open Lean in
run_cmd do
  let env ← getEnv
  let namespaceName : Name := `InfoTheory.PaperProofs.ShannonCapacityRandomGraphs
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
