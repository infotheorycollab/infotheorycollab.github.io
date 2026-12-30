import InfoTheory.PaperProofs.SparseRegressionAdaptiveThresholdSupport.Screening
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! The probability model, the parameters and Algorithm 1 of the paper.

The design has independent standard normal entries, the noise has independent
centred normal coordinates of variance `σ^2`, and the two are independent.
A sequence statement "with probability `1 - o(1)`, uniformly over all supports
of size `k`" is `Whp`: for every `ε > 0`, for all large `p`, every support `S` of size
`k p` has failure probability at most `ε`. -/

open MeasureTheory ProbabilityTheory Real Filter Finset
open scoped Topology ENNReal NNReal

noncomputable section

namespace InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold

/-- Observation space. -/
abbrev Obs (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- One draw of the design and of the noise. -/
abbrev Sample (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ × Obs n

/-- Independent standard normal entries. -/
def designMeasure (n p : ℕ) : Measure (Matrix (Fin n) (Fin p) ℝ) :=
  Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1

/-- The law of `N(0, σ^2 I_n)`. -/
def noiseMeasure (n : ℕ) (σ : ℝ) : Measure (Obs n) :=
  (Measure.pi fun _ : Fin n => gaussianReal 0 (σ^2).toNNReal).map (WithLp.toLp 2)

/-- The joint law of the independent pair `(X, z)`. -/
def regressionMeasure (n p : ℕ) (σ : ℝ) : Measure (Sample n p) :=
  (designMeasure n p).prod (noiseMeasure n σ)

instance (n p : ℕ) : IsProbabilityMeasure (designMeasure n p) :=
  inferInstanceAs (IsProbabilityMeasure
    (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin p => gaussianReal 0 1))

instance (n : ℕ) (σ : ℝ) : IsProbabilityMeasure (noiseMeasure n σ) := by
  unfold noiseMeasure
  infer_instance

instance (n p : ℕ) (σ : ℝ) : IsProbabilityMeasure (regressionMeasure n p σ) := by
  unfold regressionMeasure; infer_instance

/-- `X v` as a Euclidean vector. -/
def designApply {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (v : Fin p → ℝ) : Obs n :=
  WithLp.toLp 2 (X.mulVec v)

/-- The observation `y = X 1_S + z`. -/
def observation {n p : ℕ} (S : Finset (Fin p)) (ω : Sample n p) : Obs n :=
  designApply ω.1 (regressionIndicator S) + ω.2

/-! ### Parameters -/

/-- `L = ln (p/k)`. -/
def parL (p k : ℕ) : ℝ := log ((p : ℝ) / k)
/-- `ℓ = ln L`. -/
def parEll (p k : ℕ) : ℝ := log (parL p k)
/-- `b = √(2L)`. -/
def parB (p k : ℕ) : ℝ := √(2 * parL p k)
/-- `a = √(2/(Lℓ))`. -/
def parA (p k : ℕ) : ℝ := √(2 / (parL p k * parEll p k))
/-- `t = b + 6ℓ/b`. -/
def parT (p k : ℕ) : ℝ := parB p k + 6 * parEll p k / parB p k
/-- `μ = √(n/k)`. -/
def parMu (n k : ℕ) : ℝ := √((n : ℝ) / k)
/-- `R_max = ⌈ℓ⌉`. -/
def roundsMax (p k : ℕ) : ℕ := ⌈parEll p k⌉₊
/-- `S_max = ⌈3 log₂ p⌉`. -/
def cleanupSteps (p : ℕ) : ℕ := ⌈3 * logb 2 p⌉₊
/-- `n = ⌈k (√(2L) - √(ℓ + c))^2⌉`. -/
def sampleSize (c : ℝ) (p k : ℕ) : ℕ := ⌈(k : ℝ) * (parB p k - √(parEll p k + c))^2⌉₊
/-- `σ = p^(-α)`. -/
def noiseLevel (α : ℝ) (p : ℕ) : ℝ := (p : ℝ) ^ (-α)

/-- The normalized initial score `W_j = X_jᵀ y / √(nk)`. -/
def initialScore {n p : ℕ} (k : ℕ) (S : Finset (Fin p)) (ω : Sample n p) (j : Fin p) : ℝ :=
  columnScore ω.1 (observation S ω) j / √((n : ℝ) * k)

/-! ### Algorithm 1 -/

/-- Coordinatewise rounding to `{0,1}`, with the value `1` on `[1/2, ∞)`. -/
def binaryRound {p : ℕ} (v : Fin p → ℝ) : Fin p → ℝ := fun j => if 1/2 ≤ v j then 1 else 0

/-- One cleanup step `u ↦ round (u + Xᵀ (y - X u) / n)`. -/
def cleanupStep {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) (u : Fin p → ℝ) :
    Fin p → ℝ :=
  binaryRound fun j => u j + (1 / (n : ℝ)) * columnScore X (y - designApply X u) j

/-- The screening stage. The active set stays constant once the printed algorithm halts. -/
def screeningOutput {n p : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Finset (Fin p) :=
  screeningActive X y (parT p k) univ (roundsMax p k)

/-- Algorithm 1: adaptive residual screening followed by binary-rounding cleanup. -/
def algorithmOne {n p : ℕ} (k : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) (y : Obs n) : Fin p → ℝ :=
  (cleanupStep X y)^[cleanupSteps p] (regressionIndicator (screeningOutput k X y))

/-! ### Sequence statements -/

/-- The event `E p S` fails with probability tending to zero, uniformly over
supports of size `k p`. -/
def Whp (k n : ℕ → ℕ) (σ : ℕ → ℝ) (E : ∀ p, Finset (Fin p) → Set (Sample (n p) p)) : Prop :=
  ∀ ε > 0, ∀ᶠ p in atTop, ∀ S : Finset (Fin p), S.card = k p →
    (regressionMeasure (n p) p (σ p)).real (E p S)ᶜ ≤ ε

section WhpCalculus
variable {k n : ℕ → ℕ} {σ : ℕ → ℝ} {E F : ∀ p, Finset (Fin p) → Set (Sample (n p) p)}

theorem Whp.mono (hE : Whp k n σ E)
    (h : ∀ᶠ p in atTop, ∀ S : Finset (Fin p), S.card = k p → E p S ⊆ F p S) : Whp k n σ F := by
  intro ε hε
  filter_upwards [hE ε hε, h] with p h₁ h₂ S hS
  exact (measureReal_mono (Set.compl_subset_compl.mpr (h₂ S hS))).trans (h₁ S hS)

theorem Whp.inter (hE : Whp k n σ E) (hF : Whp k n σ F) :
    Whp k n σ (fun p S => E p S ∩ F p S) := by
  intro ε hε
  filter_upwards [hE (ε/2) (half_pos hε), hF (ε/2) (half_pos hε)] with p h₁ h₂ S hS
  rw [Set.compl_inter]
  exact (measureReal_union_le _ _).trans (by linarith [h₁ S hS, h₂ S hS])

theorem Whp.of_bound {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0))
    (h : ∀ᶠ p in atTop, ∀ S : Finset (Fin p), S.card = k p →
      (regressionMeasure (n p) p (σ p)).real (E p S)ᶜ ≤ f p) : Whp k n σ E := by
  intro ε hε
  filter_upwards [h, hf.eventually (gt_mem_nhds hε)] with p h₁ h₂ S hS
  exact (h₁ S hS).trans h₂.le

/-- The usual form: the success probability is at least `1 - ε` for all large `p`,
uniformly over the supports. -/
theorem Whp.success (hE : Whp k n σ E) : ∀ ε > 0, ∀ᶠ p in atTop, ∀ S : Finset (Fin p),
    S.card = k p → 1 - ε ≤ (regressionMeasure (n p) p (σ p)).real (E p S) := by
  intro ε hε
  filter_upwards [hE ε hε] with p h S hS
  have h₁ := measureReal_union_le (μ := regressionMeasure (n p) p (σ p)) (E p S) (E p S)ᶜ
  rw [Set.union_compl_self, probReal_univ] at h₁
  linarith [h S hS]

end WhpCalculus

end InfoTheory.PaperProofs.SparseRegressionAdaptiveThreshold
