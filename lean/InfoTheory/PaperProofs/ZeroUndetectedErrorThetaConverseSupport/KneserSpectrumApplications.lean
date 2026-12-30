import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.ForneyAchievabilityOperational
import InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverseSupport.KneserSpectrum

/-! Kneser graph and channel conclusions using the proved adjacency spectrum. -/

open InfoTheory.Known InfoTheory.Problems.ZeroUndetectedErrorCapacity
open scoped BigOperators Classical Matrix
open InfoTheory.PaperProofs.WitsenhausenForestSubadditivity (kneserGraph)

namespace InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.Operational

theorem kneserGraph_indepNumber_and_theta
    {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n) :
    indepNumber (kneserGraph n k) = (n-1).choose (k-1) ∧
      lovaszTheta (kneserGraph n k) = ((n-1).choose (k-1) : ℝ) :=
  ZeroUndetectedErrorThetaConverse.kneserGraph_indepNumber_and_theta
    lovasz1979KneserLeastEigenvalue hk hn

theorem kneserGraph_shannonCapacity_eq_theta
    {n k : ℕ} (hk : 0 < k) (hn : 2 * k ≤ n) :
    shannonCapacity (kneserGraph n k) = lovaszTheta (kneserGraph n k) :=
  ZeroUndetectedErrorThetaConverse.kneserGraph_shannonCapacity_eq_theta
    lovasz1979KneserLeastEigenvalue hk hn

theorem kneserGraphNoise_exactCapacity {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε ≤ ((n-k : ℕ) : ℝ)/n) :
    let W := kneserGraphNoise hk hn ε hε hε₁
    let L := log2 ((n-1).choose (k-1) : ℝ) - ε * log2 ((n-k-1).choose (k-1) : ℝ)
    zeroUndetectedErrorCapacity W = L ∧ thetaCirc W = L :=
  ZeroUndetectedErrorThetaConverse.kneserGraphNoise_exactCapacity
    forneyOneLetterLowerBound lovasz1979KneserLeastEigenvalue hk hn hε hε₁ hsmall

theorem kneserGraphNoise_strictSeparation {n k : ℕ} (hk : 2 ≤ k) (hn : 2*k ≤ n)
    {ε : ℝ} (hε : 0 < ε) (hε₁ : ε < 1) (hsmall : ε < ((n-k : ℕ) : ℝ)/n) :
    let W := kneserGraphNoise (show 0 < k by omega) hn ε hε hε₁
    0 < zeroUndetectedErrorCapacity W ∧ zeroUndetectedErrorCapacity W < W.capacity :=
  ZeroUndetectedErrorThetaConverse.kneserGraphNoise_strictSeparation
    forneyOneLetterLowerBound lovasz1979KneserLeastEigenvalue hk hn hε hε₁ hsmall

run_cmd do
  let names := [``kneserGraph_indepNumber_and_theta, ``kneserGraph_shannonCapacity_eq_theta,
    ``kneserGraphNoise_exactCapacity, ``kneserGraphNoise_strictSeparation]
  for name in names do
    let axioms ← Lean.collectAxioms name
    let extra := axioms.filter fun ax => !#[``propext, ``Classical.choice, ``Quot.sound].contains ax
    unless extra.isEmpty do
      throwError "{name} depends on disallowed axioms: {extra}"

end InfoTheory.PaperProofs.ZeroUndetectedErrorThetaConverse.Operational
