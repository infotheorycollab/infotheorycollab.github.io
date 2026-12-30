import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.EqualOrder
import InfoTheory.PaperProofs.BinaryCyclicCodesDensityBadSupport.Density

/-!
# Binary cyclic codes are bad for density-one lengths

Guarded entry module for `paper/binary-cyclic-codes-density-bad/main.tex`.

Numbering follows the current `main.tex` (the dyadic-stratum descent and the core-length
reduction are Remarks there, not theorems).

- **Preliminaries (spectrum):** `dim_le_card_spec`, `mem_of_freqIn_orb`
- **Odd-part reduction (proof of Theorem 1(c)):** `odd_reduction`
- **Theorem 1(a) (pointwise trace/shortened-Plotkin bound):** `pointwise_bound`
- **Theorem 1(b) (moment bound and `θ = 1` trace split):** `moment_bound_avg`,
  `moment_avg_le_prod`, `trace_theta_one`
- **Theorem 1(c) (exponential necessary condition, odd-part factorizations):** `exp_bound`,
  `nec_cond`
- **Theorem 2 (density one):** `density_one`, assuming the three cited inputs
  `MertensThird`, `SiegelWalfisz`, `BrunTitchmarsh` (see `CitedInputs.lean` for sources).
  Proved ingredients: Bonferroni/Brun sieve `thetaSieve_lower`, Step 1 `theta_lower_Y`,
  `recipA_lower`, Step 2 `second_moment`, `spoiled_sum`, `spoil_total`, `squarefull_count`,
  Step 3 `isolation_bound`, `typical_good`, and the count `density_main`.
- **Proposition 1:** `large_g_family`
- **Proposition 2:** `prodSpec_props`, `equal_order_b`, `equal_order_multi`, `equal_order_single`

Not formalized: Remark 1 (dyadic-stratum descent), Remark 3 (core-length reduction) and the
core-length remark after Theorem 1; `main.tex` labels them as proved analytically only.
-/

namespace InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad

run_cmd do
  for result in [
      ``dim_le_card_spec,
      ``mem_of_freqIn_orb,
      ``odd_reduction,
      ``pointwise_bound,
      ``moment_bound_avg,
      ``moment_avg_le_prod,
      ``trace_theta_one,
      ``exp_bound,
      ``nec_cond,
      ``large_g_family,
      ``prodSpec_props,
      ``equal_order_b,
      ``equal_order_multi,
      ``equal_order_single,
      ``isolation_bound,
      ``thetaSieve_lower,
      ``theta_lower_Y,
      ``recipA_lower,
      ``second_moment,
      ``spoiled_sum,
      ``spoil_total,
      ``squarefull_count,
      ``typical_good,
      ``density_main,
      ``density_one] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.BinaryCyclicCodesDensityBad
