import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.Defs
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.CitedInputs
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.WeightedPlotkin
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.PeriodSeparation
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.StaggeredPartitions
import InfoTheory.PaperProofs.HammingWeightSquareRootSupport.UpperBound
import Lean.Util.CollectAxioms

/-!
# Square-Root Redundancy Savings for Hamming Weight Function-Correcting Codes

Top-level Lean 4 entry module verifying all four stated results of
`paper/hamming-weight-square-root/main.tex`:

- **Theorem 1** (`WeightedPlotkin.lean`, `thm:lower`):
  - `plotkinBound_le_minRedundancy` — weighted Plotkin inequality `r_T(k, t) ≥ B_T(k, t)` (eq. 3)
  - `theorem1_lower` — `B_T(k, t) ≥ 4t - π T s - 2T` for `s = √(t/T)` and `k ≥ π T s`
  - `theorem1_upper` — `B_T(k, t) ≤ 4t - π T s + (4π + 3) T` for `s ≥ 3`
  - `theorem1_asymptotic` — uniform `O(T)` characterization `|B_T(k, t) - (4t - π T s)| ≤ (4π + 3) T`
  - `minRedundancy_ge_theorem1` — `r_T(k, t) ≥ 4t - π √(t T) - 2T`
- **Lemma 1** (`PeriodSeparation.lean`, `lem:period`, conditional on `HadamardGapInput`):
  - `lemma1_quantitative` — period separation on `1 ≤ j ≤ 2t`, `L = √(2t) + O(t^{1/8})`,
    `x - K_* = O(m x^{1/4})`, and `2 L ≤ P_min`
  - `lemma1_Pmin_asymp` — `P_min / (4t / m) → 1`
  - `lemma1_mKmin_asymp` — `m K_* / √t → 2 √2`
- **Lemma 2** (`StaggeredPartitions.lean`, `lem:bonus`):
  - `partitionDot_eval` — exact one-partition inner product (`0`, `-K`, or `K(L - 1)`)
  - `lemma2_inner_product_bound` — `c_0(z, j) ≤ 2j - D` for all `z ∈ ℤ` and `1 ≤ j ≤ 2t`
- **Theorem 2** (`UpperBound.lean`, `thm:upper`, conditional on `HadamardGapInput`):
  - `exists_suffix_strings` — exponential moment & union bound existence of low-correlation suffix
  - `exists_exact_weight_sequence` — exact-weight parity sequence (`T = 1`) with `r ≤ 4t - (2√2 - ε)√t`
  - `theorem2_upper_bound` — `r_T(k, t) ≤ 4t - (2√2 - ε)√(t T)` uniformly over `k` as `t / T → ∞`
-/

open Lean InfoTheory.PaperProofs.HammingWeightSquareRoot in
run_cmd do
  let results : List Name := [
    -- Core definitions & cited-input non-vacuity
    ``isValidFCC_iff_totalDist,
    ``exists_validFCC,
    ``plotkinBound_le_minRedundancy,
    ``isHadamardOrder_one,
    ``isHadamardOrder_two,
    ``isHadamardOrder_four,
    ``isHadamardOrder_two_pow,
    -- Theorem 1 (Weighted Plotkin optimum)
    ``sum_abs_sub_eq_two_sum_cdf,
    ``discrete_variational_bound,
    ``theorem1_lower,
    ``theorem1_upper,
    ``theorem1_asymptotic,
    ``minRedundancy_ge_theorem1,
    -- Lemma 1 (Period separation & Hadamard order asymptotics)
    ``lemma1_quantitative,
    ``lemma1_Pmin_asymp,
    ``lemma1_mKmin_asymp,
    -- Lemma 2 (Staggered partitions & inner product bound)
    ``partitionDot_eval,
    ``lemma2_inner_product_bound,
    -- Theorem 2 (Redundancy upper bound)
    ``exists_suffix_strings,
    ``exists_exact_weight_sequence,
    ``theorem2_upper_bound
  ]
  for result in results do
    let axioms ← collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
