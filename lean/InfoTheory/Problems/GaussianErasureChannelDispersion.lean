import InfoTheory.Core
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Dispersion of the Gaussian Erasure Channel Without Peak-Power Constraints

Open problem from Polyanskiy & Wu (2024), *Information Theory: From Coding to Learning*,
Ch. 22, Section 22.5, p. 437; cf. Collins & Polyanskiy (2019).

Channel: `Yᵢ = Hᵢ · (Xᵢ + Zᵢ)` (`i = 1, …, n`), where `Zᵢ ~ N(0, 1)` and `Hᵢ ~ Ber(1/2)` are
i.i.d. and independent, under the quadratic block power constraint `∑ᵢ x(m)ᵢ² ≤ nP` (`P > 0`).
Since `Xᵢ + Zᵢ` has a continuous density, `Hᵢ = 1_{Yᵢ ≠ 0}` almost surely, so the channel
output law on `ℝⁿ` is completely determined by `Yᵢ = if Hᵢ then Xᵢ + Zᵢ else 0`.

* Capacity (nats): `C(P) = (1/4) ln(1 + P)`.
* Published dispersion (nats²), from Polyanskiy & Verdú, "Scalar coherent fading channel:
  dispersion analysis", ISIT 2011, eq. (27), at `H ~ Ber(1/2)`:
  `V(P) = (ln(1 + P))² / 16 + P (P + 2) / (4 (1 + P)²) + P² / (8 (1 + P)²)`.
  Equation (27) reads `V = Var(½ ln(1 + P H²)) + ½ (1 - E[1 / (1 + P H²)]²)` in nats².

**Open question.** Without peak-amplitude constraints, is the dispersion of the Gaussian
erasure channel equal to `V(P)`? That is, for every `P > 0` and `ε ∈ (0, 1/2)`, does
`(n C(P) - ln M*(n, P, ε)) / (√n · Q⁻¹(ε)) → √(V(P))` as `n → ∞`?

**Statement fix (2026-12-23).** The earlier version of `Statement` used
`gecShellDispersion P = V(P) - P² / (8 (1 + P)²)`. That is the information variance of a symbol
of constant energy `P`. It omits the variance caused by unequal symbol energies under random
erasures, so it is not the published formula. The definition is kept for reference.

Junk-value guards:
* Decoders `dec : (Fin n → ℝ) → Fin M` are explicitly required to be `Measurable`.
* `stdGaussN n` is a probability measure on `Fin n → ℝ`, so every error event has measure
  `≤ 1 < ⊤` and `.toReal` never produces `⊤`-to-`0` junk.
* `gecLogMaxM n P ε` takes `sSup` over `{ ln M | 1 ≤ M ∧ IsGecCodeAchievable n M P ε }`,
  which is nonempty (contains `ln 1 = 0`) and bounded above (by `(n C(P) + 1) / (1 - ε)` for
  `ε < 1`, certified in `Known.Certificates.GaussianErasureChannelDispersion`).
* `ε ∈ (0, 1/2)` guarantees `gaussQinv ε > 0` (also certified), avoiding division by zero.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace InfoTheory.Problems.GaussianErasureChannelDispersion

/-- Standard i.i.d. Gaussian noise law `N(0, 1)^{⊗n}` on `ℝⁿ`. -/
noncomputable def stdGaussN (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ : Fin n => ProbabilityTheory.gaussianReal 0 1)

/-- Channel output `Yᵢ = Hᵢ (Xᵢ + Zᵢ)` for codeword `x`, erasure pattern `h`, and noise `z`. -/
def gecOut {n : ℕ} (x : Fin n → ℝ) (h : Fin n → Bool) (z : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if h i then x i + z i else 0

/-- Average error probability of an `(n, M)` code `(enc, dec)` over the Gaussian erasure channel
    `Yᵢ = Hᵢ (Xᵢ + Zᵢ)` with `Hᵢ ~ Ber(1/2)` and `Zᵢ ~ N(0, 1)` i.i.d. -/
noncomputable def gecAvgError (n M : ℕ) (enc : Fin M → Fin n → ℝ)
    (dec : (Fin n → ℝ) → Fin M) : ℝ :=
  if M = 0 then 0 else
    ((1 : ℝ) / (M : ℝ)) *
      ∑ m : Fin M,
        ((1 : ℝ) / (2 : ℝ) ^ n) *
          ∑ h : Fin n → Bool,
            (stdGaussN n { z : Fin n → ℝ | dec (gecOut (enc m) h z) ≠ m }).toReal

/-- Existence of an `(n, M)` Gaussian erasure channel code with measurable decoder,
    per-codeword power `∑ᵢ x(m)ᵢ² ≤ n P`, and average error probability `≤ ε`. -/
def IsGecCodeAchievable (n M : ℕ) (P ε : ℝ) : Prop :=
  ∃ (enc : Fin M → Fin n → ℝ) (dec : (Fin n → ℝ) → Fin M),
    Measurable dec ∧
    (∀ m : Fin M, ∑ i : Fin n, (enc m i) ^ 2 ≤ (n : ℝ) * P) ∧
    gecAvgError n M enc dec ≤ ε

/-- Logarithm `ln M*(n, P, ε)` (in nats) of the maximal codebook size achievable at blocklength
    `n`, SNR `P`, and average error probability `≤ ε`. -/
noncomputable def gecLogMaxM (n : ℕ) (P ε : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ M : ℕ, 1 ≤ M ∧ IsGecCodeAchievable n M P ε ∧ r = Real.log (M : ℝ) }

/-- Capacity of the Gaussian erasure channel (in nats): `C(P) = (1/4) ln(1 + P)`. -/
noncomputable def gecCapacity (P : ℝ) : ℝ :=
  (1 / 4 : ℝ) * Real.log (1 + P)

/-- Information variance of a symbol of constant energy `P` (in nats²):
    `(ln(1 + P))² / 16 + P (P + 2) / (4 (1 + P)²)`.
    This is **not** the channel dispersion; see `gecDispersion`. It is not used in `Statement`. -/
noncomputable def gecShellDispersion (P : ℝ) : ℝ :=
  (Real.log (1 + P)) ^ 2 / 16 + P * (P + 2) / (4 * (1 + P) ^ 2)

/-- Dispersion of the Gaussian erasure channel (in nats²), Polyanskiy & Verdú (ISIT 2011),
    eq. (27), at erasure probability `1/2`:
    `V(P) = (ln(1 + P))² / 16 + P (P + 2) / (4 (1 + P)²) + P² / (8 (1 + P)²)`. -/
noncomputable def gecDispersion (P : ℝ) : ℝ :=
  (Real.log (1 + P)) ^ 2 / 16 + P * (P + 2) / (4 * (1 + P) ^ 2) + P ^ 2 / (8 * (1 + P) ^ 2)

/-- Standard normal cumulative distribution function `Φ(t) = P(Z ≤ t)` for `Z ~ N(0, 1)`. -/
noncomputable def stdNormalCDF (t : ℝ) : ℝ :=
  (ProbabilityTheory.gaussianReal 0 1 (Set.Iic t)).toReal

/-- Inverse Gaussian tail `Q⁻¹(ε) = Φ⁻¹(1 - ε)` (positive for `0 < ε < 1/2`). -/
noncomputable def gaussQinv (ε : ℝ) : ℝ :=
  sInf { s : ℝ | 1 - ε ≤ stdNormalCDF s }

/-- **Dispersion of the Gaussian Erasure Channel Without Peak-Power Constraints
    (Polyanskiy & Wu 2024, Ch. 22, §22.5, p. 437; cf. Collins & Polyanskiy 2019).**
    For every SNR `P > 0` and every average error probability `ε ∈ (0, 1/2)`, does the
    second-order backoff `(n C(P) - ln M*(n, P, ε)) / (√n · Q⁻¹(ε))` converge to
    `√(V(P))`, with `V` the published dispersion, without peak-amplitude constraints? -/
def Statement : Prop :=
  ∀ P : ℝ, 0 < P → ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
    Filter.Tendsto
      (fun n : ℕ =>
        ((n : ℝ) * gecCapacity P - gecLogMaxM n P ε) /
          (Real.sqrt (n : ℝ) * gaussQinv ε))
      Filter.atTop (nhds (Real.sqrt (gecDispersion P)))

def problem : OpenProblem where
  id := "gaussian-erasure-channel-dispersion"
  title := "Dispersion of the Gaussian Erasure Channel Without Peak-Power Constraints"
  category := .channelCapacity
  status := .open
  posedBy := "Yury Polyanskiy and Yihong Wu"
  posedYear := 2024
  statement := Statement

end InfoTheory.Problems.GaussianErasureChannelDispersion
