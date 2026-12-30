import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.StoppedSieve
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.SubcodeBarrier
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.KrawtchoukPeeling
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PeelingDynamics
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ReturnBounds
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.ExponentialTV
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.PlantedCircuit
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.AppReturns
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.CircuitSeries
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.OddCircuitBarrier
import InfoTheory.PaperProofs.GilbertVarshamovStoppedSieveSupport.Codim4Peeling
import Lean

/-!
# Gilbert–Varshamov Stopped Sieve — Guarded Entry Module

This entry module imports the support modules formalizing
`paper/gilbert-varshamov-stopped-sieve/main.tex` and certifies via `Lean.collectAxioms`
that every top-level theorem, lemma, and certificate depends **only** on the three
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Paper-to-Lean Map
- **Lemma 1 (`lem:stopped-sieve`) & Remark 1 (`rem:two-models`):** `StoppedSieve`
- **Lemma 2 (`lem:returns`):** `ReturnBounds`
- **Theorem 1 (`thm:exp-tv`):** `ExponentialTV`
- **Theorem 2 (`thm:planted-circuit`):** `PlantedCircuit`
- **Lemma 3 (`lem:krawtchouk-peeling`):** `KrawtchoukPeeling`
- **Theorem 3(a) (`thm:codim4`(a)):** `PeelingDynamics`
- **Theorem 3(b) (`thm:codim4`(b)):** `Codim4Peeling`
- **Theorem 4 (`thm:odd-circuit-barrier`):** `OddCircuitBarrier`
- **Theorem 5 (`thm:subcode-barrier`):** `SubcodeBarrier`
- **Lemma 4 (`lem:app-returns`):** `AppReturns` and `CircuitSeries`
-/

namespace InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve

run_cmd do
  let allowed : Array Lean.Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets : Array Lean.Name := #[
    -- Lemma 1 & Remark 1 (StoppedSieve)
    ``matroid_stopped_ie_general,
    ``matroid_stopped_ie_product,
    ``stopped_sieve_two_models,
    ``stopped_sieve_two_models_product,
    -- Lemma 2 (ReturnBounds)
    ``uniform_qary_return_bound,
    ``binConv_isRadialNoninc,
    ``binary_radial_monotonicity,
    ``shortReturnF_nonneg,
    ``binary_P2_bound,
    ``binary_long_return_bound,
    -- Theorem 1 (ExponentialTV)
    ``exponential_marked_tv,
    ``uniform_min_distance_cdf,
    -- Theorem 2 (PlantedCircuit)
    ``planted_circuit_exponent_certificates,
    ``quotient_stopped_sieve_cond_pgf,
    ``planted_circuit_indep_whp,
    ``planted_circuit_code_exists,
    -- Lemma 3 (KrawtchoukPeeling)
    ``krawtchoukMinRoot_is_smallest_root,
    ``krawtchouk_rayleigh_L,
    ``krawtchouk_rayleigh_sqrt,
    ``krawtchouk_hyperplane_peeling,
    -- Theorem 3(a) (PeelingDynamics)
    ``peelT_peelTinv,
    ``peelT_eq_iff,
    ``constCT_tendsto,
    ``constCT_pos,
    ``alphaStar_asymptotic,
    ``codim4_unique_global_maximizer,
    -- Theorem 3(b) (Codim4Peeling)
    ``exists_peeling_params,
    ``deterministic_iterated_peeling,
    ``general_hits_chebyshev,
    ``general_girth_union_bound,
    ``codim4_peeling_for_family,
    ``codim4_peeling_interior_plotkin,
    ``codim4_peeling_sublinear,
    -- Theorem 4 (OddCircuitBarrier)
    ``no_avoiding_hyperplane_of_odd_circuit,
    ``odd_circuit_barrier_whp,
    -- Theorem 5 (SubcodeBarrier)
    ``subcode_barrier_part_a,
    ``subcode_barrier_part_b,
    ``subcode_barrier_part_c,
    ``subcode_barrier_part_c_asymptotic,
    -- Lemma 4 (AppReturns)
    ``subsetReturnProb_fourier,
    ``subsetReturnProb_le_of_odd,
    ``binBalancedReturnProb_fourier,
    ``app_returns_interior_plotkin,
    ``app_returns_interior_plotkin_kl,
    ``subsetFourier_hammingBall_decay,
    ``binReturnProb_fourier_sublinear,
    ``binReturnProb_short_sublinear,
    ``circuit_sums_interior_plotkin,
    ``circuit_sums_sublinear,
    ``circuitSeriesTerm_summable,
    ``circuit_series_interior_plotkin,
    ``circuit_series_sublinear
  ]
  for result in targets do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !allowed.contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.GilbertVarshamovStoppedSieve
