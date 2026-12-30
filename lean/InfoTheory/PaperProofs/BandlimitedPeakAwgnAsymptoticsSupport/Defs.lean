import Mathlib

/-!
# Shannon's bandlimited peak-limited Gaussian channel: definitions

Time is measured in Nyquist intervals (`u = 2 W t`) and amplitude in units of the peak `A`, so
signals have band `[-1/2, 1/2]` and peak one, and the white noise has intensity `1 / ρ` with
`ρ = A² / (N₀ W)`.
-/

namespace InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

/-! ### White noise -/

/-- Finite-energy real test functions, `L²(ℝ)`. -/
noncomputable abbrev Sig := Lp ℝ 2 (volume : Measure ℝ)

/-- Standard white Gaussian noise: a real random variable `W h` for each `h ∈ L²(ℝ)`, such that
every finite linear combination `∑ c_h W h` is centered Gaussian with variance `‖∑ c_h h‖²`.
Equivalently, `W` is a centered Gaussian family with `E[W h W h'] = ⟨h, h'⟩`. -/
structure IsWhiteNoise {Ω : Type*} [MeasurableSpace Ω] (W : Sig → Ω → ℝ) (P : Measure Ω) :
    Prop where
  measurable : ∀ h, Measurable (W h)
  law : ∀ (I : Finset Sig) (c : Sig → ℝ),
    P.map (fun ω => ∑ h ∈ I, c h * W h ω) = gaussianReal 0 (‖∑ h ∈ I, c h • h‖₊ ^ 2)

/-! ### Signals and codes -/

/-- The Paley--Wiener space of band `[-1/2, 1/2]`: inverse Fourier transforms of square-integrable
functions that vanish outside `[-1/2, 1/2]`. -/
def IsPaleyWiener (x : ℝ → ℝ) : Prop :=
  ∃ φ : ℝ → ℂ, MemLp φ 2 volume ∧ (∀ ξ, ξ ∉ Icc (-(1 / 2) : ℝ) (1 / 2) → φ ξ = 0) ∧
    ∀ t : ℝ, (x t : ℂ) = ∫ ξ : ℝ, φ ξ * Complex.exp (2 * Real.pi * Complex.I * ξ * t)

/-- Test functions supported (almost everywhere) in the observation set `S`. -/
noncomputable def SigOn (S : Set ℝ) := {h : Sig // ∀ᵐ t : ℝ, t ∉ S → h t = 0}

/-- What the receiver sees on `S` when `x` is sent: `⟨x, h⟩ + σ W h` for every test function `h`
supported in `S`. -/
noncomputable def obs {Ω : Type*} (W : Sig → Ω → ℝ) (S : Set ℝ) (σ : ℝ) (x : ℝ → ℝ) (ω : Ω) :
    SigOn S → ℝ :=
  fun h => (∫ t, x t * h.1 t) + σ * W h.1 ω

/-- A code with `M` strictly bandlimited, peak-limited codewords and a measurable decoder that
uses the channel output on `S` only. -/
structure Code (S : Set ℝ) (M : ℕ) where
  word : Fin M → ℝ → ℝ
  bandlimited : ∀ w, IsPaleyWiener (word w)
  peak : ∀ w t, |word w t| ≤ 1
  dec : (SigOn S → ℝ) → Fin M
  dec_meas : Measurable dec

/-- Error probability of message `w`. -/
noncomputable def Code.err {S : Set ℝ} {M : ℕ} (C : Code S M) {Ω : Type*} [MeasurableSpace Ω]
    (W : Sig → Ω → ℝ) (P : Measure Ω) (σ : ℝ) (w : Fin M) : ℝ≥0∞ :=
  P {ω | C.dec (obs W S σ (C.word w) ω) ≠ w}

/-- Energy of codeword `w` outside `[0, T]`. -/
noncomputable def Code.exterior {S : Set ℝ} {M : ℕ} (C : Code S M) (T : ℝ) (w : Fin M) : ℝ :=
  ∫ t in (Icc 0 T)ᶜ, (C.word w t) ^ 2

/-- `R` (nats per Nyquist interval) is achievable: for every tolerance `ε` and every large duration
`T` there is a code with at least `exp (T R)` words, maximal error at most `ε`, and at most `ε T`
energy of each codeword outside `[0, T]`. The receiver observes the output on `S T`. -/
def Achievable {Ω : Type*} [MeasurableSpace Ω] (W : Sig → Ω → ℝ) (P : Measure Ω)
    (S : ℝ → Set ℝ) (ρ R : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀ : ℝ, ∀ T ≥ T₀, ∃ (M : ℕ) (C : Code (S T) M),
    Real.exp (T * R) ≤ M ∧ (∀ w, C.err W P (Real.sqrt ρ)⁻¹ w ≤ ENNReal.ofReal ε) ∧
      ∀ w, C.exterior T w ≤ ε * T

/-- Operational capacity in nats per Nyquist interval at peak signal-to-noise ratio `ρ`. -/
noncomputable def capacity {Ω : Type*} [MeasurableSpace Ω] (W : Sig → Ω → ℝ) (P : Measure Ω)
    (S : ℝ → Set ℝ) (ρ : ℝ) : ℝ :=
  sSup {R | Achievable W P S ρ R}

/-! ### Bandlimited sign transitions -/

/-- The Bernstein space of type `τ`: restrictions to `ℝ` of entire functions `G` with
`‖G z‖ ≤ C exp (τ |Im z|)`. For `τ = π` these are the bounded functions with spectrum in
`[-1/2, 1/2]`. -/
def IsBernstein (τ : ℝ) (g : ℝ → ℝ) : Prop :=
  ∃ G : ℂ → ℂ, Differentiable ℂ G ∧ (∀ x : ℝ, G x = g x) ∧
    ∃ C : ℝ, ∀ z : ℂ, ‖G z‖ ≤ C * Real.exp (τ * |z.im|)

/-- Bandlimited transitions from `-1` to `+1` that never exceed one in modulus. -/
structure IsTransition (g : ℝ → ℝ) : Prop where
  bernstein : IsBernstein Real.pi g
  bound : ∀ t, |g t| ≤ 1
  atBot : Tendsto g atBot (𝓝 (-1))
  atTop : Tendsto g atTop (𝓝 1)

/-- Possible finite costs `∫ (1 - g²)` of a transition. -/
def transitionCosts : Set ℝ :=
  {d | ∃ g, IsTransition g ∧ Integrable (fun t => 1 - g t ^ 2) ∧ ∫ t, (1 - g t ^ 2) = d}

/-- The least cost of one bandlimited sign change. -/
noncomputable def transitionCost : ℝ := sInf transitionCosts

end InfoTheory.PaperProofs.BandlimitedPeakAwgnAsymptotics
