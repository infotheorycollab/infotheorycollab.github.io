import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.HybridPosterior
import InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimalitySupport.OperationalModel
import InfoTheory.PaperProofs.GaussianRelayFinitePowerCapacitySupport.ContinuousInformation

/-! The published Gaussian specialization of hybrid coding with finite time sharing. -/

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality

open GaussianRelayFinitePowerCapacity (mutualInformation conditionalMutualInformation)

abbrev HybridSample := EuclideanSpace ℝ (Fin 5)

structure GaussianHybridParameters where
  q : Fin 2 → ℝ
  gains : Fin 2 → ℝ
  digital : Fin 2 → ℝ
  q_pos : ∀ i, 0 < q i

namespace GaussianHybridParameters

def source (ρ : ℝ) : HybridSample → Fin 2 → ℝ :=
  gaussianReadouts (modeRotation * hybridModeRows ρ)

def receiver (s : GaussianHybridParameters) (ρ : ℝ) : HybridSample → Fin 3 → ℝ :=
  gaussianReadouts (hybridReceivedRows ρ (s.q 0) (s.q 1) (s.gains 0) (s.gains 1)
    (s.digital 0) (s.digital 1))

def aux (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) (z : HybridSample) : ℝ :=
  s.receiver ρ z i.castSucc

def output (s : GaussianHybridParameters) (ρ : ℝ) (z : HybridSample) : ℝ :=
  s.receiver ρ z 2

def input (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) (z : HybridSample) : ℝ :=
  s.gains i * source ρ z i + s.digital i * s.aux ρ i z

def power (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) : ℝ :=
  ∫ z, (s.input ρ i z) ^ 2 ∂stdGaussian HybridSample

def distortion (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) : ℝ :=
  let μ := stdGaussian HybridSample
  let m := MeasurableSpace.comap (s.receiver ρ) inferInstance
  ∫ z, (source ρ z i - μ[fun z => source ρ z i | m] z) ^ 2 ∂μ

def individualSource (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  conditionalMutualInformation (stdGaussian HybridSample) (s.aux ρ i) (fun z => source ρ z i)
    (s.aux ρ (1 - i))

def individualChannel (s : GaussianHybridParameters) (ρ : ℝ) (i : Fin 2) : ℝ≥0∞ :=
  conditionalMutualInformation (stdGaussian HybridSample) (s.aux ρ i) (s.output ρ)
    (s.aux ρ (1 - i))

def sumSource (s : GaussianHybridParameters) (ρ : ℝ) : ℝ≥0∞ :=
  mutualInformation (stdGaussian HybridSample) (fun z => (s.aux ρ 0 z, s.aux ρ 1 z))
    (fun z => (source ρ z 0, source ρ z 1))

def sumChannel (s : GaussianHybridParameters) (ρ : ℝ) : ℝ≥0∞ :=
  mutualInformation (stdGaussian HybridSample) (fun z => (s.aux ρ 0 z, s.aux ρ 1 z)) (s.output ρ)

end GaussianHybridParameters

/-- The three strict information inequalities are averaged under the
independent finite state. The distortion is the corresponding MMSE average.

The cited input is Theorem 1 and Section II(c) of Minero, Lim and Kim,
IEEE Transactions on Information Theory 61 (2015), with coded time sharing
from Section II-A. -/
def GaussianHybridCodingAchievable : Prop :=
  ∀ {t : ℕ} (states : Fin t → GaussianHybridParameters) (weight : Fin t → ℝ)
    (ρ p : ℝ), 0 < ρ → ρ < 1 → 0 < p →
    (∀ j, 0 ≤ weight j) → (∑ j, weight j) = 1 →
    (∀ i, (∑ j, weight j * (states j).power ρ i) < p) →
    (∀ j i, (states j).individualSource ρ i ≠ ⊤ ∧ (states j).individualChannel ρ i ≠ ⊤) →
    (∀ j, (states j).sumSource ρ ≠ ⊤ ∧ (states j).sumChannel ρ ≠ ⊤) →
    (∀ i, (∑ j, weight j * ((states j).individualSource ρ i).toReal) <
      ∑ j, weight j * ((states j).individualChannel ρ i).toReal) →
    ((∑ j, weight j * ((states j).sumSource ρ).toReal) <
      ∑ j, weight j * ((states j).sumChannel ρ).toReal) →
    ∀ ε : ℝ, 0 < ε →
      MacDistortionsAchievable ρ p (fun i => (∑ j, weight j * (states j).distortion ρ i) + ε)

end InfoTheory.PaperProofs.BivariateGaussianMacHybridOptimality
