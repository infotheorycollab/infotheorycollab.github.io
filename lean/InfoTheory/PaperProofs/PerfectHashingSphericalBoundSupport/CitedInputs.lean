import InfoTheory.Core.Entropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.AtTopBot.Basic

/-! Published results used as explicit hypotheses.

Only one external theorem enters the formalization: the Kabatiansky–Levenshtein
bound on spherical codes. It is stated below as a named proposition, never as an
axiom, and appears as an explicit hypothesis of the rate theorem that uses it. -/

noncomputable section

open InfoTheory Filter Real
open scoped InnerProductSpace

namespace InfoTheory.PaperProofs.PerfectHashingSphericalBound

/-- The spherical exponent as a function of the sine of the angle. -/
def klSineExponent (S : ℝ) : ℝ :=
  ((1+S)/(2*S)) * log2 ((1+S)/(2*S)) - ((1-S)/(2*S)) * log2 ((1-S)/(2*S))

/-- The sizes attained by finite unit spherical codes in dimension `N` whose pairwise
inner products are at most `s`. -/
def sphericalCodeSizes (N : ℕ) (s : ℝ) : Set ℕ :=
  {m | ∃ p : Fin m → EuclideanSpace ℝ (Fin N),
    (∀ i, ‖p i‖ = 1) ∧ ∀ i j, i ≠ j → ⟪p i,p j⟫_ℝ ≤ s}

/-- The optimum size `A(N, θ)` for the cosine threshold `s = cos θ`. -/
def sphericalCodeMax (N : ℕ) (s : ℝ) : ℕ := sSup (sphericalCodeSizes N s)

/-- **Cited input (Kabatiansky–Levenshtein).** G. A. Kabatiansky and V. I. Levenshtein,
"On bounds for packings on a sphere and in space," Problemy Peredachi Informatsii 14(1):3–25,
1978 (Probl. Inf. Transm. 14(1):1–17), Theorem 4, Eq. (54); in the form of H. Cohn and
Y. Zhao, "Sphere packing bounds via spherical codes," Duke Math. J. 163(10):1965–2002, 2014,
Eq. (2.6) (arXiv:1212.5966v2): for every fixed angle `0 < θ < π/2`,
`limsup_{N→∞} (1/N) log₂ A(N, θ) ≤ ((1+sin θ)/(2 sin θ)) log₂((1+sin θ)/(2 sin θ))
 - ((1-sin θ)/(2 sin θ)) log₂((1-sin θ)/(2 sin θ))`.
It is stated in the published generality: every acute angle, all dimensions, base-two
logarithms, and the limsup written as an eventual bound with arbitrary slack `ε`. -/
def KabatianskyLevenshteinBound : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < π/2 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ N : ℕ in atTop, log2 (sphericalCodeMax N (Real.cos θ) : ℝ) / N ≤
      klSineExponent (Real.sin θ) + ε

end InfoTheory.PaperProofs.PerfectHashingSphericalBound
