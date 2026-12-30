import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.GaussianExponentialDual
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Kkt
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMean
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.ZeroSlackDual
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.UniquenessAndAtomZero
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.BinaryCurvature
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.Plateau
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.PlateauAsymptotics
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.SmallMeanRatio
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.CitedInputs
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.TailLemma
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.PeakPenaltyKKT
import InfoTheory.PaperProofs.OpticalIntensityPeakPlateauSupport.PeakPenalty

/-! # Optical-intensity peak plateau

Complete Lean 4 formalization of the analytic results of the manuscript
"Peak-Inactive Binary Plateaus, Sharp Peak-Penalty Laws, and Zero-Slack Duality Bounds
for the Optical Intensity Channel":

- `ZeroSlackDual`: Theorem 4 (zero-slack piecewise Gaussian–exponential duality bound,
  unique root `δ₀ ∈ (0, 1)`, single-parameter continuous-density bound `U₁(E; δ)`,
  high-SNR asymptote and strict non-asymptotic low-SNR bound for `E ≤ e^{-9/2}`).
- `UniquenessAndAtomZero`: Lemma 1 (uniqueness of capacity-achieving distributions,
  atom at zero, redundancy of the average constraint for `α ≥ 1/2`, and mean `A/2`).
- `BinaryCurvature`: Theorem 1 (exact `sech²` curvature formula, unimodality about `c`,
  unique threshold `A_conv > √(2π)`, universal binary optimality for `A ≤ A_conv`, and
  the scalar criterion when `h''_{A, α}(A) ≤ 0`).
- `Plateau` & `PlateauAsymptotics`: Theorem 2 (exact peak-inactive binary plateau `[x₁, x₂]`,
  strict increase for `A > x₂`, non-concavity of `A ↦ C_B^{abs}(A, E)`, and analytic
  existence and low-`E` asymptotics of the plateau).
- `CitedInputs`, `PeakPenaltyKKT`, `PeakPenalty`: Theorem 3 (differentiability `C_A'(m) = λ > 0`,
  bounded support gaps, sharp tail mass `P*([R, ∞)) = Θ_m(e^{-λ R})`, sharp peak-penalty law
  `C_A(m) - F_R(m) = Θ_m(e^{-λ R})`, and near-optimal support cardinality lower bound
  `K_min(m, ε) = Ω_m(ln(1/ε))`, conditional on the cited published existence of a Model A
  optimizer packaged in `ModelAOptimizerExists`).
- `TailLemma`: Proposition 2 (shifted-exponential dual tail lemma, `ψ(0) = 1`, finite-interval
  dual reduction, convexity of `x ↦ x²/2 - f(x)`, and two-sided quadratic cell envelope).
- `SmallMean` & `SmallMeanRatio`: Small-mean capacity expansion and peak-ratio limit `min(θ, 1)`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns : Name := `InfoTheory.PaperProofs.OpticalIntensityPeakPlateau
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (name, info) in env.constants.toList do
    if ns.isPrefixOf name && info.isTheorem then
      count := count + 1
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do
          throwError "{name} depends on disallowed axiom {dependency}"
  logInfo m!"Axiom guard passed for {count} theorems in {ns}"
