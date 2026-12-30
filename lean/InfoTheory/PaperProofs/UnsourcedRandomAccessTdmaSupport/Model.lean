import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.LiminfLimsup

/-!
# The many-user Gaussian multiple-access channel with per-user error

`K` users, blocklength `n`, `M` messages per user. User `i` has its own codebook `c i : Fin M → ℝⁿ`
with `‖c i m‖² ≤ A`. The receiver sees `Y = ∑ i, c i (W i) + Z` with `Z` standard Gaussian and uniform
independent messages. A decision rule gives, for every output `y` and user `i`, the conditional
probabilities `b y i m` with which it announces message `m`; a deterministic decoder is the case of
indicator functions.
-/

namespace InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
open MeasureTheory ProbabilityTheory Real Filter
open scoped RealInnerProductSpace ENNReal NNReal

/-- `ℝⁿ` with its Euclidean structure. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- A system of codebooks, one per user. -/
abbrev Codebooks (n K M : ℕ) := Fin K → Fin M → Euc n

/-- Peak energy constraint on every codeword of every user. -/
def PeakEnergy {n K M : ℕ} (c : Codebooks n K M) (A : ℝ) : Prop := ∀ i m, ‖c i m‖ ^ 2 ≤ A

/-- The noiseless channel output for the message vector `w`. -/
noncomputable def signal {n K M : ℕ} (c : Codebooks n K M) (w : Fin K → Fin M) : Euc n :=
  ∑ i, c i (w i)

/-- A (possibly randomized) one-estimate-per-user decision rule: `b y i m` is the conditional
probability that the estimate of user `i` is `m`, given the channel output `y`. -/
structure Decoder (n K M : ℕ) where
  b : Euc n → Fin K → Fin M → ℝ
  measurable : ∀ i m, Measurable fun y => b y i m
  nonneg : ∀ y i m, 0 ≤ b y i m
  sum_one : ∀ y i, ∑ m, b y i m = 1

/-- Probability that user `i` is decoded correctly: uniform messages, standard Gaussian noise. -/
noncomputable def success {n K M : ℕ} (c : Codebooks n K M) (d : Decoder n K M) (i : Fin K) : ℝ :=
  (∑ w : Fin K → Fin M, ∫ z, d.b (signal c w + z) i (w i) ∂stdGaussian (Euc n)) / (M : ℝ) ^ K

/-- Per-user probability of error. -/
noncomputable def pupe {n K M : ℕ} (c : Codebooks n K M) (d : Decoder n K M) : ℝ :=
  (∑ i, (1 - success c d i)) / K

/-- Energy `A` is achievable at blocklength `n` with `K` users and error at most `ε`. -/
def Achievable (n K M : ℕ) (ε A : ℝ) : Prop :=
  ∃ c : Codebooks n K M, ∃ d : Decoder n K M, PeakEnergy c A ∧ pupe c d ≤ ε

/-- Least peak codeword energy at blocklength `n` (value `∞` if no energy suffices). -/
noncomputable def minEnergy (n K M : ℕ) (ε : ℝ) : ℝ≥0∞ :=
  ⨅ (A : ℝ≥0) (_ : Achievable n K M ε A), (A : ℝ≥0∞)

/-- Asymptotic minimum codeword energy at user density `μ`: `K = ⌊μ n⌋`. -/
noncomputable def limitEnergy (M : ℕ) (μ ε : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => minEnergy n ⌊μ * n⌋₊ M ε) atTop

/-- Asymptotic minimum energy per bit `E_b/N₀ = A/(2k)` for `k`-bit payloads. -/
noncomputable def limitEnergyPerBit (k : ℕ) (μ ε : ℝ) : ℝ≥0∞ :=
  limitEnergy (2 ^ k) μ ε / (2 * k)

section SingleUser
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] {M : ℕ}

/-- Likelihood of the codeword `a` against pure noise. -/
noncomputable def lik (a y : F) : ℝ := exp (⟪a, y⟫ - ‖a‖ ^ 2 / 2)

/-- Largest likelihood among the codewords of a constellation. -/
noncomputable def maxLik (C : Fin M → F) (y : F) : ℝ := ⨆ m, lik (C m) y

/-- Success probability of maximum-likelihood decoding for one user alone,
`P_c(C) = (1/M) ∫ max_m φ(x - c_m) dx`, written relative to the noise law. -/
noncomputable def Pc (C : Fin M → F) : ℝ := (∫ z, maxLik C z ∂stdGaussian F) / M

/-- Affine dimension of a constellation. -/
noncomputable def affDim (C : Fin M → F) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ (Set.range C))
end SingleUser

/-- Constellations of `M` points of energy at most `A` in `ℝ^{M-1}`. -/
def Ball (M : ℕ) (A : ℝ) : Set (Fin M → Euc (M - 1)) := {C | ∀ m, ‖C m‖ ^ 2 ≤ A}

/-- Best single-user success probability at energy `A`. -/
noncomputable def PcStar (M : ℕ) (A : ℝ) : ℝ := sSup (Pc '' Ball M A)

/-- Optimal single-user constellations. -/
def Optimal (M : ℕ) (A : ℝ) : Set (Fin M → Euc (M - 1)) := {C ∈ Ball M A | Pc C = PcStar M A}

/-- Least affine dimension of an optimal single-user constellation. -/
noncomputable def R1 (M : ℕ) (A : ℝ) : ℕ := sInf (affDim '' Optimal M A)

end InfoTheory.PaperProofs.UnsourcedRandomAccessTdma
