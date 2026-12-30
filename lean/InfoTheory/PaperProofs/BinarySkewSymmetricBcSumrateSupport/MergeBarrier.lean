import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.CanonicalReduction
import InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrateSupport.NLetterWeighted

/-!
# Theorem 4: One-point Marton dual criterion and barrier decomposition

The analytic proof covers the normalized upper bound and the two-use implication,
the exact row and column merge gains and canonical reduction, and the singularity-free
barrier and projective cone. The paper's exact arithmetic verifier checks the finite
chart enumeration and the stationarity and Hessian bounds on the printed boxes.
-/

namespace InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

open InfoTheory InfoTheory.Problems.BinarySkewSymmetricBc

/-- **Theorem 4(a), exact evaluation, unique attainment at `q*`, and two-letter implication:**
Using `GengJogNairWang13 binarySkewSymmetricBC`:
1. `B_{T_0}(1/2, 0) = (1/2) h(q*/2) - (1/2) h((1-q*)/2) - q*` where `q* = q_a (1/2)`;
2. `q*` is the unique maximizer of the `U = X` branch on `[0, 1]`;
3. `h(1/4) + B_{T_0}(1/2, 0) = R_{M,sum}(T_0)`;
4. If `B_{T_0^{⊗ 2}}(1/2, 0) = 2 B_{T_0}(1/2, 0)`, then `R_{M,sum}(T_0^{⊗ 2}) / 2 ≤ R_{M,sum}(T_0)`. -/
theorem bssc_dualFuncB_eq_and_unique
    (hGJNW : GengJogNairWang13 binarySkewSymmetricBC) :
    let qstar := q_a (1 / 2)
    dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) =
      (1 / 2 : ℝ) * binaryEntropy (qstar / 2) - (1 / 2 : ℝ) * binaryEntropy ((1 - qstar) / 2) - qstar ∧
    (∀ q ∈ Set.Icc (0 : ℝ) 1, q ≠ qstar →
      (1 / 2 : ℝ) * binaryEntropy (q / 2) - (1 / 2 : ℝ) * binaryEntropy ((1 - q) / 2) - q <
        dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0)) ∧
    binaryEntropy (1 / 4) + dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) =
      martonSumRate binarySkewSymmetricBC ∧
    (dualFuncB (bcPower binarySkewSymmetricBC 2) (1 / 2) (fun _ => 0) =
        2 * dualFuncB binarySkewSymmetricBC (1 / 2) (fun _ => 0) →
      martonSumRate (bcPower binarySkewSymmetricBC 2) / 2 ≤ martonSumRate binarySkewSymmetricBC) := by
  intro qstar
  obtain ⟨_, hValue, hStrict, hRate⟩ := bssc_dualFuncB_value_and_unique hGJNW
  refine ⟨hValue, ?_, hRate, ?_⟩
  · intro q hq hne
    rw [hValue]
    exact hStrict q hq hne
  · intro h2B
    have hn := nletter_onepoint_dual_criterion (n := 2) (by omega)
    norm_num at hn
    rw [h2B] at hn
    linarith

end InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate

run_cmd do
  for result in [``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dualFuncB_value_and_unique,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.nletter_onepoint_dual_criterion,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_marton_twoUse_eq_of_dual,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.column_merge_lemma,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.row_merge_lemma,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_dual₂_canonical_chart_maximum,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productChart_attains_two_dual,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_channelCone_concave_and_convex,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.barrier_channelCone_eq_components,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_barrier_printed,
      ``InfoTheory.PaperProofs.BinarySkewSymmetricBcSumrate.bssc_productFace_projectiveCone_convex] do
    let axioms ← Lean.collectAxioms result
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{result} depends on disallowed axioms: {extra}"
