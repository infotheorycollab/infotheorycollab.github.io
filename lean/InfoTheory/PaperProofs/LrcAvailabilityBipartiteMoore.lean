import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Achieve
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Cyclic
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.KMax
import InfoTheory.PaperProofs.LrcAvailabilityBipartiteMooreSupport.Plane

/-!
# Exact finite-length distance of locally recoverable codes with availability

Entry module. The numbered results are

* `proposition_one`, `hall_completion`, `mds_regime`, `k4_classification`;
* `cyclic_theorem` (Theorem 1), `moore_converse` and `kpart_tight` (Theorem 2);
* `girth_attains` and `moore_edges` (regular graphs without short cycles), with the
  projective-plane case `prime_power_attains` and its smallest instance `heawood_attains`;
* `switching_theorem` and `switching_conditions` (switching);
* `kmax_formula`, `half_rate_unique` and `half_rate_distance` (dimension).

No published theorem is assumed. The guard below checks the axioms of each of them.
-/

namespace InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore

run_cmd do
  for result in #[``proposition_one, ``hall_completion, ``mds_regime, ``cyclic_theorem,
      ``k4_classification, ``moore_converse, ``kpart_tight, ``switching_theorem,
      ``switching_conditions, ``kmax_formula, ``half_rate_unique, ``half_rate_distance,
      ``girth_attains, ``moore_edges, ``prime_power_attains, ``heawood_attains] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.LrcAvailabilityBipartiteMoore
