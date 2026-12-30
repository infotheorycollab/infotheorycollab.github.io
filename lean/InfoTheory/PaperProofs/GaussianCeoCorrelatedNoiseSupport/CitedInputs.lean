import InfoTheory.PaperProofs.GaussianCeoCorrelatedNoiseSupport.Region

/-!
# Cited inputs: published operational outer bounds (Lemma 3 of the paper)

The operational rate-distortion region of the correlated-noise CEO problem is not modelled in
Lean.  The upper bounds of Theorem 2 and Proposition 2 compose the published outer bounds below
(which hold for every operationally achievable pair, by the cited references) with the
Lean-proved comparison theorems.  Each bound is recorded here as a named `Prop` on the
exponential rate variables `x = 2^{-2R₁}`, `y = 2^{-2R₂}` of the normalized difference problem
`T = A - cB` (`A`, `B` unit-variance Gaussian with correlation `r`) at distortion `d`.  They are
used only as explicit hypotheses, never as axioms; each is shown satisfiable below, and
`OuterSound.gaussBTPoints_outer_sound` proves that every Gaussian Berger–Tung point satisfies all
three (so none of them is mis-stated in a way that excludes achievable pairs).  The paper gives an
operational proof of each bound in Lemma 3; the genie and degraded bounds follow arguments of the
type used by Wagner (IEEE Trans. IT 57(1):79–94, 2011), whose full text was not consulted, so no
exact correspondence with a numbered bound of that paper is claimed.
-/

namespace InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise

/-- Conditional entropy-power-inequality bounds: `d ≥ x(α + (r - c)² y)` and
`d ≥ y(c² α + (1 - r c)² x)`.  Source: conditional EPI (Cover–Thomas, *Elements of Information
Theory*, 2nd ed., Thm. 17.7.3) applied as in Oohama, IEEE Trans. IT 43(6):1912–1923, 1997, and
Wagner, IEEE Trans. IT 57(1):79–94, 2011.  Published generality: every pair in the operational
region of the two-encoder quadratic Gaussian problem with jointly Gaussian sources. -/
def EpiOuterBounds (r c d x y : ℝ) : Prop :=
  x * ((1 - r ^ 2) + (r - c) ^ 2 * y) ≤ d ∧ y * (c ^ 2 * (1 - r ^ 2) + (1 - r * c) ^ 2 * x) ≤ d

/-- One-parameter common-factor genie bound: for every `u ∈ [r², 1]`,
`d ≥ (1 - u) x + c² (1 - r²/u) y`.  Proved operationally in the paper (Lemma 3(b)) by revealing a
common Gaussian factor to the decoder, following the type of argument in A. B. Wagner, "On
distributed compression of linear functions," IEEE Trans. IT 57(1):79–94, 2011.  Generality:
every operationally achievable pair for `T = A - cB`, `r ∈ (0, 1)`. -/
def GenieOuterBound (r c d x y : ℝ) : Prop :=
  ∀ u : ℝ, r ^ 2 ≤ u → u ≤ 1 → (1 - u) * x + c ^ 2 * (1 - r ^ 2 / u) * y ≤ d

/-- Degraded-observation sum-rate bound `d² ≥ α x y min(V, c²)`.  Proved operationally in the
paper (Lemma 3(c)) by a degradedness argument following Wagner, IEEE Trans. IT 57(1):79–94, 2011.
Generality: every operationally achievable pair for `T = A - cB`. -/
def DegradedOuterBound (r c d x y : ℝ) : Prop :=
  (1 - r ^ 2) * x * y * min (1 + c ^ 2 - 2 * r * c) (c ^ 2) ≤ d ^ 2

/-- Non-vacuity: at zero rates (`x = y = 1`) and `d = V`, the EPI bounds hold (sample instance
`r = c = 1/2`). -/
theorem epiOuterBounds_nonvacuous : EpiOuterBounds (1 / 2) (1 / 2) 1 1 1 := by
  unfold EpiOuterBounds; norm_num

theorem genieOuterBound_nonvacuous : GenieOuterBound (1 / 2) (1 / 2) 1 1 1 := by
  intro u hu1 hu2
  have hu0 : 0 < u := lt_of_lt_of_le (by norm_num) hu1
  have : (1 / 2 : ℝ) ^ 2 * (1 - (1 / 2) ^ 2 / u) * 1 ≤ 1 / 4 := by
    have : 0 ≤ (1 / 2 : ℝ) ^ 2 / u := by positivity
    nlinarith
  nlinarith

theorem degradedOuterBound_nonvacuous : DegradedOuterBound (1 / 2) (1 / 2) 1 1 1 := by
  unfold DegradedOuterBound
  have : min (1 + (1 / 2 : ℝ) ^ 2 - 2 * (1 / 2) * (1 / 2)) ((1 / 2) ^ 2) ≤ (1 / 2) ^ 2 :=
    min_le_right _ _
  norm_num at this ⊢

end InfoTheory.PaperProofs.GaussianCeoCorrelatedNoise
